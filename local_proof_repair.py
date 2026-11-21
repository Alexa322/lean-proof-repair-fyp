"""Bounded deterministic proof *cleanup*, subject to independent Lean rechecking.

Does not generate induction tactics, theorem-specific lemmas, or saved proofs.
Only removes a redundant last tactic when Lean explicitly reports that no goals
remain. No candidate is accepted without a fresh Lean compiler check.
"""
from __future__ import annotations

import re
from dataclasses import dataclass


@dataclass(frozen=True)
class Repair:
    description: str
    candidate: str


# Deliberately narrow: removing arbitrary lines from a proof is unsafe.
_TACTIC = re.compile(r'^\s*(?:simp(?:_all|_only)?\b.*|omega\b.*|ring\b.*|'
                     r'linarith\b.*|nlinarith\b.*|aesop\b.*|rfl\s*|'
                     r'assumption\s*|skip\s*)$')


def propose_repairs(proof: str, diagnostics: list[str]) -> list[Repair]:
    text = '\n'.join(diagnostics).lower()
    if 'no goals to be solved' not in text:
        return []
    lines = proof.rstrip().splitlines()
    if len(lines) < 2:
        return []
    last = lines[-1]
    if not _TACTIC.fullmatch(last):
        return []
    cleaned = '\n'.join(lines[:-1]).rstrip() + '\n'
    if not cleaned.lstrip().startswith('by'):
        return []
    return [Repair(f'Removed redundant trailing tactic: {last.strip()}', cleaned)]
