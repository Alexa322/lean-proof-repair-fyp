"""Stage 3.3.9: multi-state evidence-only probe for standalone `have` lines.

The diagnostic copy is separate from the proof submitted for verification.
Every complete Lean state is retained within bounded storage/prompt limits.
"""
from __future__ import annotations

from pathlib import Path
import json
import re

from stage31_localized_repair import proof_start_line
from stage32_transport import atomic_json, digest
from stage339_evidence import (
    _execute, collect_reported_states, join_reported_states,
    MAX_REPORTED_STATE_MESSAGES,
)

_HAVE = re.compile(r'^\s*have\s+[^\n]*?:=')


def probe_have_line(tp, definition: str, theorem: str, proof: str,
                    error_line: int, folder, label: str) -> str | None:
    lines = proof.rstrip().splitlines()
    if not lines or lines[0].strip() != 'by':
        return None
    index = error_line - proof_start_line(definition.strip(), theorem.strip())
    if index < 1 or index >= len(lines):
        return None
    original = lines[index]
    if not _HAVE.match(original):
        return None
    indent = original[:len(original) - len(original.lstrip(' \t'))]
    if len(indent) < 2 or '\t' in indent:
        return None

    patched = '\n'.join(lines[:index] + [indent + 'trace_state', original] + lines[index+1:]) + '\n'
    source = (
        'import Mathlib\n\n' + definition.strip() + '\n\n'
        + theorem.strip() + ' := ' + patched.rstrip() + '\n'
    )
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    evidence_path = folder / (label + '_goal_evidence.json')
    if evidence_path.exists():
        prior = json.loads(evidence_path.read_text(encoding='utf-8'))
        if prior.get('source_sha256') != digest(source):
            raise RuntimeError('Diagnostic source changed on resume')
        states = prior.get('reported_states', [])
        joined, _, _ = join_reported_states(states)
        return joined or None

    audit = _execute(tp, source, folder, label + '_goal')
    states = collect_reported_states(audit)
    joined, returned_count, truncated = join_reported_states(states)
    atomic_json(evidence_path, {
        'source_sha256': digest(source),
        'lean_exit_code': audit.get('exit_code'),
        'reported_states': states[:MAX_REPORTED_STATE_MESSAGES],
        'reported_state_count': len(states),
        'reported_state_message_count': len(states),
        'stored_state_count': min(len(states), MAX_REPORTED_STATE_MESSAGES),
        'returned_state_count': returned_count,
        'returned_state_message_count': returned_count,
        'returned_states_truncated': truncated or len(states) > 12,
        'evidence_only': True,
        'original_error_line': error_line,
        'insertion_kind': 'before_standalone_have',
    })
    return joined or None
