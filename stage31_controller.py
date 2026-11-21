"""Stage 3.1: compiler-grounded proof-controller decisions.

This module never fabricates proof steps. It may delete a provably redundant
source suffix ONLY when Lean reports `No goals to be solved` on its first line.
The caller must recompile the complete theorem and retain immutable headers.

Other actions here concern bookkeeping and repair selection, not proof content.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import re
from typing import Sequence

from lean_diagnostics_stage2_1 import analyze
from stage31_localized_repair import proof_start_line, select_site, Site

INDENT = re.compile(r"^[ \t]*")
CASE_HEADER = re.compile(r"^\s*(?:\|\s+[^\n]*=>|·(?:\s|$))")
TACTIC = re.compile(r"^\s*(?!--|/-)(?:[A-Za-z_][A-Za-z_0-9']*|<;>|\{)(?:\s|\[|$|\.)")


def sha(text: str) -> str:
    return hashlib.sha256(text.encode('utf-8')).hexdigest()[:16]


def diagnostic_fingerprint(errors: Sequence[str]) -> tuple[tuple[str, str, str], ...]:
    """Classify issues without relying on shifting absolute source line numbers."""
    out = []
    for item in analyze(errors)['issues']:
        msg = re.sub(r'(?m)^line \d+:\d+:\s*', '', item['message'])
        msg = re.sub(r'\s+', ' ', msg).strip()[:200]
        out.append((item['kind'], (item['goal'] or '')[:200], msg))
    return tuple(out)


def feedback_changed(old_errors: Sequence[str], new_errors: Sequence[str]) -> bool:
    """A changed report is not a proof of progress, but can expose new failures."""
    return diagnostic_fingerprint(old_errors) != diagnostic_fingerprint(new_errors)


@dataclass(frozen=True)
class SuffixDeletion:
    candidate: str
    first_deleted_index: int
    deleted_lines: tuple[str, ...]
    reason: str


def _indent(line: str) -> int:
    return len(INDENT.match(line).group().expandtabs(4))


def _parent_boundary(lines: list[str], index: int) -> tuple[int, int]:
    """Determine enclosing Lean case/bullet boundary; return (header indent, end)."""
    current = _indent(lines[index])
    parent_idx = None
    for j in range(index - 1, 0, -1):
        if not lines[j].strip():
            continue
        if _indent(lines[j]) < current and CASE_HEADER.match(lines[j]):
            parent_idx = j
            break
    if parent_idx is None:
        # Same-indent tactics in a root `by` form one sequential script;
        # truncation of root suffix is conservative but Lean must recheck.
        return 0, len(lines)
    level = _indent(lines[parent_idx])
    for j in range(index + 1, len(lines)):
        if lines[j].strip() and _indent(lines[j]) <= level:
            return level, j
    return level, len(lines)


def propose_redundant_suffix(proof: str, definition: str, theorem: str,
                             errors: Sequence[str]) -> SuffixDeletion | None:
    """Remove the failed tactic and rest of its branch, preserving siblings.

    The first deleted line must be identified by a *real* Lean error location.
    Never delete a branch/case header or any line before the reported failure.
    This is only an experiment: the whole patched theorem must pass Lean.
    """
    lines = proof.rstrip().splitlines()
    if len(lines) < 3 or lines[0].strip() != 'by':
        return None
    base = proof_start_line(definition.strip(), theorem.strip())
    issues = [x for x in analyze(errors)['issues'] if x['kind'] == 'redundant_tactic']
    for issue in issues:
        if issue['line'] is None:
            continue
        index = issue['line'] - base
        if index < 2 or index >= len(lines):
            continue
        line = lines[index]
        if (not line.strip() or CASE_HEADER.match(line)
                or not TACTIC.match(line)):
            continue
        # Don't discard an entire only-child branch from its beginning:
        # there must be an earlier tactic in the same enclosing script.
        _, stop = _parent_boundary(lines, index)
        if stop <= index or (stop - index) > 50:
            continue
        before = [x for x in lines[1:index] if x.strip() and not CASE_HEADER.match(x)]
        if not before:
            continue
        patched = lines[:index] + lines[stop:]
        if not patched or patched[0].strip() != 'by':
            continue
        changed = '\n'.join(patched).rstrip() + '\n'
        if changed.strip() == proof.strip():
            continue
        return SuffixDeletion(
            candidate=changed, first_deleted_index=index,
            deleted_lines=tuple(lines[index:stop]),
            reason=f'Lean reported No goals to be solved at absolute line {issue["line"]}; '
                   f'deleted offending tactic and {stop-index-1} later lines in its proof scope',
        )
    return None


def choose_correctness_repair(attempt: int, max_calls: int, previous: str,
                              definition: str, theorem: str, errors: Sequence[str],
                              attempted_sites: set[tuple], *,
                              last_action: str = '') -> tuple[str, Site | None, str]:
    """Bounded tactic -> branch -> whole-proof escalation.

    One initial full proof; at most one tactic and one branch repair; final
    call always remains a fresh whole-proof proposal. Ambiguous/nonprogress
    sites escalate, never loop on the same source range+diagnostics.
    """
    if attempt == 1 or attempt >= max_calls or not previous or not errors:
        return 'whole', None, 'Initial or final budget slot: whole proof'
    if last_action == 'whole_format_rejected':
        return 'whole', None, 'Previous model output rejected before Lean check'
    types = analyze(errors)['by_type']
    if 'redundant_tactic' in types:
        return 'whole', None, 'Redundant tactic could not be safely deleted'
    prefer_branch = attempt >= 3 or 'unsolved_goals' in types
    site = select_site(previous, definition, theorem, errors,
                       prefer_branch=prefer_branch)
    if site is None:
        return 'whole', None, 'No suitable Lean-positioned repair region'
    key = (site.kind, site.start, site.stop, sha(site.original), diagnostic_fingerprint(errors))
    if key in attempted_sites:
        return 'whole', None, 'Same repair site and diagnostics already attempted'
    if prefer_branch and site.kind != 'branch':
        return 'whole', None, 'Branch escalation not possible from compiler position'
    if last_action == 'branch':
        return 'whole', None, 'Branch repair was already attempted'
    return site.kind, site, 'Lean-positioned tactic/branch repair'
