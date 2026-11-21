"""Stage 3.3.8: complete compiler-sourced diagnostic evidence, never a proof or verdict.

The verifier continues to use the original test.verify and independent final check.
Temporary Lean files here are disposable diagnostic probes only. No printed goal,
severity or snippet is ever interpreted as a successful theorem proof.
"""
from __future__ import annotations

import json
import re
from pathlib import Path
from uuid import uuid4

from stage32_transport import atomic_json, atomic_text, digest
from stage31_localized_repair import proof_start_line

ANONYMOUS_NAMES = re.compile(r"(?<![\w])(?:[\w']*✝[\w'⁰¹²³⁴⁵⁶⁷⁸⁹₀-₉]*)")
STATE = re.compile(r'(?m)^\s*⊢\s*')
POSITION = re.compile(r'^(\s*)(?:rw|rewrite|simp|simpa|simp_all|exact|apply|refine|omega|aesop|linarith|nlinarith|ring|rfl|constructor|split_ifs|split|cases|case|have|change|assumption|norm_num|positivity|tauto|norm_cast|unfold|dsimp|all_goals|first|next|rename_i|calc)\b')


def contains_anonymous_name(source: str) -> bool:
    return bool(ANONYMOUS_NAMES.search(source))


def _execute(tp, source: str, folder: Path, label: str):
    """Run Lean on a separate temporary file and save raw, severity-tagged JSON."""
    path = tp.LEAN_PROJECT / ('stage338_probe_' + uuid4().hex[:16] + '.lean')
    atomic_text(folder / (label + '_source.lean'), source)
    try:
        atomic_text(path, source)
        result = tp.run_lean(path.name, timeout=160)
        if result is None:
            payload = {'exit_code': None, 'messages': [], 'timed_out': True}
        else:
            payload = {
                'exit_code': result.returncode,
                'messages': [
                    {'severity': m.get('severity', 'unknown'),
                     'line': (m.get('pos') or {}).get('line') if isinstance(m.get('pos'), dict) else None,
                     'column': (m.get('pos') or {}).get('column') if isinstance(m.get('pos'), dict) else None,
                     'kind': str(m.get('kind') or ''),
                     'data': str(m.get('data') or '')[:24000]}
                    for m in tp.lean_messages(result) if isinstance(m, dict)
                ],
                'stderr_excerpt': (result.stderr or '')[:1500],
            }
        payload['source_sha256'] = digest(source)
        atomic_json(folder / (label + '_evidence.json'), payload)
        return payload
    finally:
        path.unlink(missing_ok=True)


def severity_audit(tp, definition: str, extra: str, folder, label: str):
    """Distinguish warnings from errors. Does NOT override test.verify verdict."""
    folder = Path(folder)
    source = 'import Mathlib\n\n' + definition.strip() + ('\n\n' + extra.strip() if extra.strip() else '') + '\n'
    cache = folder / (label + '_severity_evidence.json')
    if cache.is_file():
        value = json.loads(cache.read_text(encoding='utf-8'))
        if value.get('source_sha256') != digest(source):
            raise RuntimeError('Diagnostic source mismatch on resume')
        return value
    value = _execute(tp, source, folder, label + '_severity')
    atomic_json(cache, value)
    return value


def summarize_severity(audit: dict | None, *, max_chars=1400) -> str:
    if not audit:
        return ''
    items = audit.get('messages', [])
    lines = [f"Lean --json audit exit code: {audit.get('exit_code')} (evidence only; original checker decides verification)."]
    for item in items[:6]:
        lines.append(f"[{item['severity']}] line {item.get('line')}:{item.get('column')}: {item['data'][:250]}")
    if not items and audit.get('stderr_excerpt'):
        lines.append('stderr: ' + audit['stderr_excerpt'][:300])
    return '\n'.join(lines)[:max_chars]


def inject_state_before_line(proof: str, definition: str, theorem: str, error_line: int):
    """Insert trace_state at the real failing proof line, without editing proof itself.

    Only supports a standalone tactic line. Never fabricates a Lean state or
    inserts into theorem headers, case headers or term-mode expressions.
    """
    lines = proof.rstrip().splitlines()
    if not lines or lines[0].strip() != 'by':
        return None
    first = proof_start_line(definition.strip(), theorem.strip())
    index = error_line - first
    if not (1 <= index < len(lines)):
        return None
    original = lines[index]
    indent = original[:len(original) - len(original.lstrip(' \t'))]
    # A bullet with an inline tactic is still one Lean tactic position. Probe
    # by splitting ONLY the diagnostic copy, leaving the actual proof intact.
    bullet = re.match(r'^(?P<indent>[ \t]*)·[ \t]+(?P<tactic>.+)$', original)
    if bullet and POSITION.match(indent + bullet['tactic']):
        replacement = [indent + '· trace_state', indent + '  ' + bullet['tactic']]
    else:
        # Inline case tactics are transformed similarly in the probe only.
        case = re.match(r'^(?P<indent>[ \t]*\|[ \t]+[^\n]*?=>)[ \t]+(?P<tactic>.+)$', original)
        if case and POSITION.match('  ' + case['tactic']):
            replacement = [case['indent'], indent + '  trace_state',
                           indent + '  ' + case['tactic']]
        elif POSITION.match(original) and not original.strip().startswith(('case ', 'have ')):
            replacement = [indent + 'trace_state', original]
        else:
            # No sound tactic position found; do not invent a proof state.
            return None
    return '\n'.join(lines[:index] + replacement + lines[index+1:]) + '\n'


MAX_REPORTED_STATE_MESSAGES = 12
MAX_TRACE_MESSAGE_CHARS = 24000
MAX_RETURNED_TRACE_CHARS = 24000


def collect_reported_states(audit: dict) -> list[str]:
    """Retain all bounded Lean trace messages containing an actual goal marker."""
    result = []
    for item in audit.get('messages', []):
        data = str(item.get('data') or '')
        if item.get('severity') in {'information', 'info', 'trace'} and STATE.search(data):
            result.append(data[:MAX_TRACE_MESSAGE_CHARS])
    return result


def join_reported_states(states: list[str]) -> tuple[str, int, bool]:
    """Join whole trace messages up to a prompt-safe cap; never cut a state."""
    chunks = []
    used = 0
    for state in states[:MAX_REPORTED_STATE_MESSAGES]:
        chunk = state.strip()
        if not chunk:
            continue
        extra = len(chunk) + (2 if chunks else 0)
        if used + extra > MAX_RETURNED_TRACE_CHARS:
            break
        chunks.append(chunk)
        used += extra
    return '\n\n'.join(chunks), len(chunks), len(chunks) < len(states)


def correctness_goal_probe(tp, definition: str, theorem: str, proof: str,
                           error_line: int | None, folder, label: str):
    """Return every retained Lean-printed pre-tactic state, not just the first two.

    The temporary source is diagnostic-only. It is never the source passed to
    test.verify and cannot establish theorem validity.
    """
    if error_line is None:
        return None
    patched = inject_state_before_line(proof, definition, theorem, error_line)
    if patched is None:
        return None
    source = 'import Mathlib\n\n' + definition.strip() + '\n\n' + theorem.strip() + ' := ' + patched.rstrip() + '\n'
    folder = Path(folder)
    result_path = folder / (label + '_goal_evidence.json')
    if result_path.is_file():
        prior = json.loads(result_path.read_text(encoding='utf-8'))
        if prior.get('source_sha256') != digest(source):
            raise RuntimeError('Goal probe source changed on resume')
        states = prior.get('reported_states', [])
        joined, _, _ = join_reported_states(states)
        return joined or None

    audit = _execute(tp, source, folder, label + '_goal')
    states = collect_reported_states(audit)
    joined, returned_count, truncated = join_reported_states(states)
    evidence = {
        'source_sha256': digest(source),
        'lean_exit_code': audit.get('exit_code'),
        'reported_states': states[:MAX_REPORTED_STATE_MESSAGES],
        'reported_state_count': len(states),
        'reported_state_message_count': len(states),
        'stored_state_count': min(len(states), MAX_REPORTED_STATE_MESSAGES),
        'stored_state_message_count': min(len(states), MAX_REPORTED_STATE_MESSAGES),
        'returned_state_count': returned_count,
        'returned_state_message_count': returned_count,
        'truncated_lean_message_count': sum(
            bool(item.get('data_truncated')) for item in audit.get('messages', [])
        ),
        'returned_states_truncated': (
            truncated or len(states) > MAX_REPORTED_STATE_MESSAGES
            or any(bool(item.get('data_truncated')) for item in audit.get('messages', []))
        ),
        'evidence_only': True,
        'original_error_line': error_line,
        'insertion_kind': 'before_reported_tactic',
    }
    atomic_json(result_path, evidence)
    return joined or None


def proof_path_attribution(report: dict) -> dict:
    """Explicit categories for verified proofs, not just request counts."""
    status = report.get('status')
    origin = report.get('proof_origin') or ''
    if status != 'lean_verified' or not report.get('verified'):
        path = 'not_verified'
    elif 'localized_repair_and_cleanup' in origin:
        path = 'opus_localized_plus_deterministic_cleanup'
    elif 'localized_repair' in origin:
        path = 'opus_localized_only'
    elif 'local_cleanup' in origin:
        path = 'opus_whole_plus_deterministic_cleanup'
    elif origin == 'opus_generated':
        path = 'opus_whole_only'
    else:
        path = 'other_verified_origin'
    return {'proof_path': path, 'verified': path != 'not_verified',
            'localized_model_requests': report.get('localized_correctness_opus_calls', 0),
            'cleanup_attempts': report.get('local_cleanup_attempts', 0),
            'cleanup_successes': report.get('local_cleanup_successes', 0),
            'transport_attempts': (report.get('api_transport') or {}).get('api_attempts_started', 0),
            'logical_model_requests': (report.get('api_transport') or {}).get('logical_requests', 0)}
