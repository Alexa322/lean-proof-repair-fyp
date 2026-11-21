"""Stage 3.3.1: structural-only Lean bullet restoration and compiler-led branch selection.

No theorem-specific proof text is generated here. Opus authors every tactic.
The original proof region, theorem and sibling branches are guarded by Stage 3's
existing source hashes, and the caller independently checks the complete theorem.
"""
from __future__ import annotations

import re
from typing import Sequence

from lean_diagnostics_stage2_1 import analyze
from stage31_controller import choose_correctness_repair as choose_stage31, diagnostic_fingerprint, sha
from stage31_localized_repair import (Site, apply_fragment as apply_stage31_fragment,
    extract_fragment, localized_prompt as stage31_localized_prompt, select_site)

_LEAN_TACTIC_HEAD = re.compile(r"^[A-Za-z_][A-Za-z_0-9'!?]*(?=\s|\[|\(|$)")
_BULLET = re.compile(r'^·(?:\s|$)')
_CASE_OR_BULLET_LINE = re.compile(r'(?m)^\s*(?:·(?:\s|$)|\|\s)')


def restore_existing_bullet(raw: str, site: Site) -> tuple[str, bool, str]:
    """Restore *only* an omitted first `·`, not rewrite tactic text or case headers.

    The original site must itself begin with a bullet. If an Opus response is
    malformed, contains a new sibling branch, or doesn't have an identifiable
    tactic at its start, leave it for the strict old rejection path. This
    function does not decide Lean validity or create a proof.
    """
    original = site.original.lstrip()
    if not _BULLET.match(original):
        return raw, False, ''
    body, reason = extract_fragment(raw)
    if body is None:
        return raw, False, reason
    lines = body.splitlines()
    if not lines or not lines[0].strip():
        return raw, False, 'No first tactic to wrap in original bullet'
    first = lines[0].lstrip(' \t')
    if _BULLET.match(first):
        return raw, False, ''
    # Do not convert case headers, commands or multiple model-authored branches.
    if first.startswith('|') or _CASE_OR_BULLET_LINE.search(body):
        return raw, False, 'Refusing to normalize a fragment containing a sibling branch'
    if first.startswith(('--', '/-', '#')) or not _LEAN_TACTIC_HEAD.match(first):
        return raw, False, 'First replacement line is not an identifiable Lean tactic'
    prefix = lines[0][:len(lines[0]) - len(first)]
    lines[0] = prefix + '· ' + first
    return '\n'.join(lines), True, 'Restored only the original leading `·` bullet'


def apply_structural_fragment(proof: str, site: Site, raw: str) -> tuple[str | None, str, bool]:
    """Scope-limited patch; boolean indicates a bullet was supplied by controller.

    The normal Stage 3 hash/branch/safety protections remain in force. Source
    replacement is still rejected if it attempts to change siblings/headers.
    """
    prepared, normalized, reason = restore_existing_bullet(raw, site)
    if reason and not normalized:
        # Retain an explanatory rejection for unsafe attempted structure.
        return None, reason, False
    candidate, problem = apply_stage31_fragment(proof, site, prepared)
    return candidate, problem, normalized


def _multi_errors_in_site(site: Site, errors: Sequence[str]) -> bool:
    """At least two distinct actual compiler errors in one bounded branch.

    Position mapping stays based on Lean's real reported lines. Distinct
    diagnostics may share a line (e.g. unknown lemma + simp made no progress).
    Errors in sibling branches do not count towards this branch's threshold.
    """
    if site.kind != 'branch':
        return False
    lo, hi = site.start_line, site.start_line + site.stop - site.start
    hits = [x for x in analyze(errors)['issues']
            if x['line'] is not None and lo <= x['line'] < hi
            and x['kind'] != 'redundant_tactic']
    return len({(x['kind'], x['line'], x['message']) for x in hits}) >= 2 \
        and len({x['kind'] for x in hits}) >= 2


def choose_correctness_repair(attempt: int, max_calls: int, previous: str,
                              definition: str, theorem: str, errors: Sequence[str],
                              attempted_sites: set[tuple], *,
                              last_action: str = '') -> tuple[str, Site | None, str]:
    """Promote multi-error *same branch* repair on attempt 2 when warranted.

    All other choices are delegated to the existing audited Stage 3.1 policy.
    Final attempt remains a whole proof; the 4-call cap is never modified.
    """
    if (1 < attempt < max_calls and previous and errors
            and last_action not in {'whole_format_rejected', 'branch'}
            and 'redundant_tactic' not in analyze(errors)['by_type']):
        site = select_site(previous, definition, theorem, errors, prefer_branch=True)
        if site is not None and _multi_errors_in_site(site, errors):
            key = (site.kind, site.start, site.stop, sha(site.original),
                   diagnostic_fingerprint(errors))
            if key not in attempted_sites:
                return ('branch', site,
                        'At least two distinct Lean-reported errors occur in the same '
                        'bounded case branch; repair this branch without changing siblings')
    return choose_stage31(attempt, max_calls, previous, definition, theorem,
                          errors, attempted_sites, last_action=last_action)


def localized_prompt(definition: str, theorem: str, proof: str, site: Site,
                     errors: Sequence[str], rejection: str = '') -> str:
    """Generic, source-state grounded goal planning; not a theorem-specific hint."""
    base = stage31_localized_prompt(definition, theorem, proof, site, errors, rejection)
    # Clarify the inherited prompt's stricter bullet wording, without changing
    # case-header rules or granting permission to create new sibling branches.
    if site.original.lstrip().startswith('·'):
        base = base.replace(
            'leading `·` bullet or `| ... =>` case header if the marked lines begin with one.',
            'existing `·` bullet (you may omit it on the first line; the controller restores '
            'only that marker), or the exact `| ... =>` case header when applicable.')
    extras = [
        'STAGE 3.3.1 GENERIC PROOF-STATE RULES:',
        'Use the exact Lean-reported goal and local hypotheses, if present.',
        'Before applying an induction hypothesis, ensure its conclusion really matches '
        'the current goal; if not, prove the required goal transformation using '
        'available branch hypotheses and Lean-verified tactics first.',
        'Do not treat a hypothesis `decide (P) = true` as a proof of P without '
        'a valid Lean conversion; do not guess constant or hypothesis names.',
        'Return proof tactics only; no analysis, declarations, or sibling cases.',
    ]
    if site.original.lstrip().startswith('·'):
        extras.append('Your replacement is inside the EXISTING `·` branch. '
                      'You may omit the leading `·` on the FIRST line; the '
                      'controller will restore that existing marker exactly. '
                      'Never add a second or sibling branch.')
    elif site.original.lstrip().startswith('|'):
        extras.append('Preserve the original `| ... =>` case header exactly.')
    if site.kind == 'branch':
        extras.append('This bounded branch may contain multiple compiler errors. '
                      'Repair all of its locally reported problems, preserving '
                      'the immutable surrounding proof.')
    return base + '\n' + '\n'.join(extras) + '\n'
