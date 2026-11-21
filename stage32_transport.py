"""Durable Opus request journal and explicit bounded outer retry loop.

No theorem-specific knowledge lives here. Completed responses are replayed
verbatim across resumes, while the caller rechecks Lean. The Anthropic SDK may
also retry internally; those HTTP-level retries are not observable here.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import random
import re
import time
from datetime import datetime, timezone


def utcnow():
    return datetime.now(timezone.utc).isoformat()


def atomic_text(path: Path, text: str):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + f'.tmp.{os.getpid()}.{random.getrandbits(32):08x}')
    try:
        with tmp.open('w', encoding='utf-8') as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def atomic_json(path: Path, content):
    atomic_text(path, json.dumps(content, ensure_ascii=False, indent=2) + '\n')


def digest(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def classify_error(exc):
    """Classify transport/status errors, never blindly retry bad prompts/auth."""
    name = type(exc).__name__
    status = getattr(exc, 'status_code', None)
    if status is not None:
        try:
            status = int(status)
        except (TypeError, ValueError):
            status = None
    retry_statuses = {408, 409, 425, 429}
    if status is not None:
        return ('transient' if status in retry_statuses or 500 <= status <= 599
                else 'permanent'), status
    if name in {'APITimeoutError', 'APIConnectionError', 'RateLimitError',
                'InternalServerError', 'ServiceUnavailableError',
                'ConnectTimeout', 'ReadTimeout', 'ConnectError', 'ReadError',
                'TimeoutError', 'ConnectionError', 'BrokenPipeError'} or isinstance(
                exc, (TimeoutError, ConnectionError, BrokenPipeError)):
        return 'transient', None
    return 'permanent', None


def retry_delay(attempt, exc, *, base=2.0, cap=30.0):
    """Non-random bounded exponential backoff; honor numeric Retry-After."""
    delay = min(cap, base * 2 ** max(0, attempt - 1))
    headers = getattr(getattr(exc, 'response', None), 'headers', None)
    if headers is not None:
        val = headers.get('retry-after') if hasattr(headers, 'get') else None
        try:
            if val is not None:
                delay = max(delay, min(cap, float(val)))
        except (ValueError, TypeError):
            pass
    return delay


class TransientOpusFailure(RuntimeError):
    """The logical proof request can be resumed without losing prior answers."""


class PermanentOpusFailure(RuntimeError):
    """Authentication, configuration, or prompt failure; do not auto-retry."""


class OpusJournal:
    """Drop-in replacement for Stage 3.1's OpusBudget.ask().

    Counters:
      used: logical unique candidate requests (same benchmark attempt budget)
      api_attempts_started: outer calls to pa.ask_opus incl. retries/resumes
      transient_failures: failures reported at the outer invocation boundary
      retry_invocations: outer calls after the first for a request
      replayed: responses loaded from disk in this *process* (not new calls)
    """

    def __init__(self, pa, folder, *, max_calls=35, max_retries=2,
                 base_delay=2.0, delay_cap=30.0, sleeper=time.sleep,
                 full_prompts=True):
        self.pa = pa
        self.folder = Path(folder).resolve()
        self.journal_path = self.folder / 'opus_request_ledger.json'
        self.max_calls = max_calls
        self.max_retries = max_retries
        self.base_delay = base_delay
        self.delay_cap = delay_cap
        self.sleeper = sleeper
        self.full_prompts = full_prompts
        self.model = os.getenv('ANTHROPIC_MODEL', pa.MODEL)
        self.replayed = 0
        self.resumed_pending = 0
        self.resumed_in_process = 0
        if self.journal_path.exists():
            data = json.loads(self.journal_path.read_text(encoding='utf-8'))
            if data.get('schema') != 1 or not isinstance(data.get('requests'), dict):
                raise ValueError('Unrecognized Opus request ledger; refusing unsafe resume')
            self._data = data
        else:
            self._data = {'schema': 1, 'requests': {}, 'created_at': utcnow()}
            self._persist()

    @property
    def used(self):
        return len(self._data['requests'])

    def count_case(self, case):
        return sum(e['case'] == case for e in self._data['requests'].values())

    def case_metrics(self, case):
        xs = [e for e in self._data['requests'].values() if e['case'] == case]
        return {
            'logical_requests': len(xs),
            'api_attempts_started': sum(e.get('api_attempts_started', 0) for e in xs),
            'retry_invocations': sum(max(0, e.get('api_attempts_started', 0) - 1) for e in xs),
            'transient_failures': sum(e.get('transient_failures', 0) for e in xs),
            'permanent_failures': sum(e.get('permanent_failures', 0) for e in xs),
        }

    def _persist(self):
        self._data['updated_at'] = utcnow()
        atomic_json(self.journal_path, self._data)

    def metrics(self):
        entries = list(self._data['requests'].values())
        attempts = sum(e.get('api_attempts_started', 0) for e in entries)
        return {
            'logical_opus_requests': len(entries),
            'api_attempts_started': attempts,
            'outer_retry_invocations': sum(max(0, e.get('api_attempts_started', 0) - 1) for e in entries),
            'transient_api_failures': sum(e.get('transient_failures', 0) for e in entries),
            'permanent_api_failures': sum(e.get('permanent_failures', 0) for e in entries),
            'completed_opus_responses': sum(e.get('status') == 'complete' for e in entries),
            'pending_opus_requests': sum(e.get('status') != 'complete' for e in entries),
            'replayed_responses_this_session': self.replayed,
            'resumed_pending_requests_this_session': self.resumed_pending,
            'sdk_internal_retries_visible': False,
        }

    def ask(self, *, case, phase, attempt, system, prompt, case_folder):
        # macOS /var is a symlink to /private/var. Resolve BOTH operands
        # before computing a ledger-relative path, or Path.relative_to()
        # may raise ValueError before Opus is called.
        case_folder = Path(case_folder).resolve()
        key = f'{case}/{phase}/{attempt:02d}'
        fp = digest('\n'.join([self.model, system, prompt]))
        entries = self._data['requests']
        entry = entries.get(key)
        if entry is None:
            if self.used >= self.max_calls:
                raise RuntimeError('Global Opus call budget exhausted')
            number = self.used + 1
            stem = f'opus_{phase}_{attempt:02d}_call_{number:02d}'
            entry = {
                'case': case, 'phase': phase, 'attempt': attempt,
                'logical_call_number': number, 'prompt_sha256': fp,
                'model': self.model, 'status': 'pending',
                'api_attempts_started': 0, 'transient_failures': 0,
                'permanent_failures': 0, 'created_at': utcnow(),
                'response_file': str((case_folder / (stem + '_response.txt')).relative_to(self.folder)),
            }
            entries[key] = entry
            self._persist()  # checkpoint BEFORE any paid or timed-out call
            atomic_text(case_folder / (stem + '_system.txt'), system.rstrip() + '\n')
            atomic_text(case_folder / (stem + '_prompt.txt'), prompt.rstrip() + '\n')
        else:
            number = entry['logical_call_number']
            stem = f'opus_{phase}_{attempt:02d}_call_{number:02d}'
            if entry.get('prompt_sha256') != fp or entry.get('model') != self.model:
                raise RuntimeError(f'Resume prompt/model drift for {key}; refusing to replay stale response')
        print('\n' + '=' * 84 + f'\nOPUS REQUEST #{number} — {case} / {phase} / attempt {attempt}\n' + '=' * 84, flush=True)
        print('Model:', self.model, '| logical request:', key)
        if self.full_prompts:
            print('SYSTEM:\n' + system + '\n\nUSER:\n' + prompt)
        else:
            print('Complete prompts saved to', case_folder)
        response_file = self.folder / entry['response_file']
        if entry['status'] == 'complete':
            if not response_file.is_file():
                raise RuntimeError('Journal says response is complete but response file missing: ' + str(response_file))
            answer = response_file.read_text(encoding='utf-8').strip()
            if not answer or digest(answer) != entry.get('response_sha256'):
                raise RuntimeError('Saved response corrupted; refusing to continue from checkpoint')
            self.replayed += 1
            print('STAGE 3.2: REPLAY verified saved response; zero API calls for this request')
            print('\nREPLAYED OPUS RESPONSE —', case, '/', phase, '/', attempt)
            print(answer)
            return answer
        if entry.get('api_attempts_started', 0):
            self.resumed_pending += 1
            print('STAGE 3.2: Resuming a pending request after earlier failed transport attempt')
        for attempt_index in range(1, self.max_retries + 2):
            entry['api_attempts_started'] += 1
            entry['status'] = 'inflight'
            entry['last_started_at'] = utcnow()
            self._persist()
            try:
                answer = self.pa.ask_opus(prompt, system=system, max_tokens=6500)
                if not isinstance(answer, str) or not answer.strip():
                    raise RuntimeError('Opus returned an empty/non-text response')
                answer = answer.strip()
                atomic_text(response_file, answer + '\n')
                entry.update({'status': 'complete', 'response_sha256': digest(answer),
                              'completed_at': utcnow(), 'latest_error': None})
                self._persist()
                print('\nACTUAL OPUS RESPONSE —', case, '/', phase, '/', attempt)
                print(answer)
                return answer
            except Exception as exc:
                category, status = classify_error(exc)
                entry['latest_error'] = {'category': category, 'type': type(exc).__name__,
                                         'status_code': status, 'message': str(exc)[:600],
                                         'at': utcnow()}
                entry['status'] = 'failed_transient' if category == 'transient' else 'failed_permanent'
                entry['transient_failures' if category == 'transient' else 'permanent_failures'] += 1
                self._persist()
                atomic_text(case_folder / (stem + '_api_error.txt'),
                            json.dumps(entry['latest_error'], indent=2) + '\n')
                if category == 'permanent':
                    print(f'STAGE 3.2: Non-retryable API error: {type(exc).__name__}: {exc}')
                    raise PermanentOpusFailure(f'{key}: {type(exc).__name__}: {exc}') from exc
                if attempt_index > self.max_retries:
                    print('STAGE 3.2: Transient failure after bounded retries; checkpoint preserved')
                    raise TransientOpusFailure(f'{key}: {type(exc).__name__}: {exc}') from exc
                delay = retry_delay(attempt_index, exc, base=self.base_delay, cap=self.delay_cap)
                print(f'STAGE 3.2: Retrying transient {type(exc).__name__} after {delay:g}s '
                      f'(outer attempt {attempt_index+1}/{self.max_retries+1})', flush=True)
                self.sleeper(delay)
