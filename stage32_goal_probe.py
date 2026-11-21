"""Optional temporary Lean `trace_state` probe for failed termination tactics.

This is evidence collection, NOT a proof attempt. Never use the diagnostic
version as a verified definition or substitute it for the Opus-authored code.
"""
from __future__ import annotations

from pathlib import Path
import json
import re
from uuid import uuid4

from stage32_transport import atomic_json, atomic_text, digest


def insert_trace_state(block):
    """Trace the entry goal immediately after the unique decreasing_by."""
    lines = block.rstrip().splitlines()
    indices = [i for i, line in enumerate(lines) if re.match(r'^decreasing_by\s*$', line.strip())]
    if len(indices) != 1 or indices[0] == len(lines) - 1:
        return None
    index = indices[0]
    if any(line.strip() == 'trace_state' for line in lines[index+1:]):
        return None
    return '\n'.join(lines[:index + 1] + ['  trace_state'] + lines[index + 1:]) + '\n'


def probe_goal(tp, definition, term_block, folder, name, *, timeout=120, max_chars=4500):
    """Use the same Lean toolchain as the main checker; preserve all diagnostics.

    Returns None when Lean cannot provide an explicit state. The instrumented
    source is stored in the case directory, not project/check.lean.
    """
    patched = insert_trace_state(term_block)
    if patched is None:
        return None
    folder = Path(folder)
    prior = folder / (name + '_probe_result.json')
    if prior.is_file():
        existing = json.loads(prior.read_text(encoding='utf-8'))
        if (existing.get('definition_sha256') == digest(definition.strip())
                and existing.get('termination_sha256') == digest(term_block.strip())):
            states = existing.get('reported_states', [])
            return '\n\n'.join(states[:2])[:max_chars] if states else None
        raise RuntimeError('Termination probe changed on resume: refusing mismatched saved goal')
    src = ('import Mathlib\n\n' + definition.strip() + '\n\n' + patched.rstrip() + '\n')
    atomic_text(folder / (name + '_probe_source.lean'), src)
    lean_name = 'stage32_probe_' + uuid4().hex[:16] + '.lean'
    path = tp.LEAN_PROJECT / lean_name
    states = []
    try:
        atomic_text(path, src)
        result = tp.run_lean(lean_name, timeout=timeout)
        if result is None:
            return None
        messages = list(tp.lean_messages(result))
        for m in messages:
            data = str(m.get('data') or '').strip()
            if m.get('severity') in {'info', 'information', 'trace'} and '⊢' in data:
                states.append(data[:max_chars])
        atomic_json(folder / (name + '_probe_result.json'), {
            'evidence_kind': 'Lean trace_state diagnostic probe, not verified proof',
            'lean_exit_code': result.returncode,
            'reported_states': states[:3],
            'reported_state_count': len(states),
            'definition_sha256': digest(definition.strip()),
            'termination_sha256': digest(term_block.strip()),
        })
    finally:
        path.unlink(missing_ok=True)
    return '\n\n'.join(states[:2])[:max_chars] if states else None
