"""Additional evidence-only Lean trace_state probe for a standalone `have` line.

Stage 3.3's original probe excludes `have`; these probes are new, separate
files that never replace or modify the proof submitted for verification.
"""
from __future__ import annotations

from pathlib import Path
import json
import re

from stage31_localized_repair import proof_start_line
from stage32_transport import atomic_json, digest
from stage33_evidence import _execute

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
    source = ('import Mathlib\n\n' + definition.strip() + '\n\n' +
              theorem.strip() + ' := ' + patched.rstrip() + '\n')
    folder = Path(folder)
    evidence_path = folder / (label + '_goal_evidence.json')
    if evidence_path.exists():
        prior = json.loads(evidence_path.read_text(encoding='utf-8'))
        if prior.get('source_sha256') != digest(source):
            raise RuntimeError('Diagnostic source changed on resume')
        return '\n\n'.join(prior.get('reported_states', [])[:2])[:3500] or None
    audit = _execute(tp, source, folder, label + '_goal')
    states = [str(x.get('data', ''))[:3500] for x in audit.get('messages', [])
              if x.get('severity') in {'information', 'info', 'trace'} and '⊢' in str(x.get('data', ''))]
    atomic_json(evidence_path, {
        'source_sha256': digest(source), 'lean_exit_code': audit.get('exit_code'),
        'reported_states': states[:3], 'reported_state_count': len(states),
        'evidence_only': True, 'original_error_line': error_line,
        'insertion_kind': 'before_standalone_have',
    })
    return '\n\n'.join(states[:2])[:3500] or None
