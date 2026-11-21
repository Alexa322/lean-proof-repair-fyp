"""Stage 3.3.4: compiler-evidenced, progress-preserving final branch repair.

This module does not synthesize mathematical proof steps, infer Lean goals or
claim a branch is proved. The live Lean checker remains the sole verifier.
All diagnostics are taken from existing Lean output and original source lines.
"""
from __future__ import annotations

from collections import Counter
import re
from typing import Sequence

from lean_diagnostics_stage2_1 import analyze
from stage31_controller import diagnostic_fingerprint, sha
from stage31_localized_repair import Site, proof_start_line, select_site
from stage331_localized_repair import (
    apply_structural_fragment, localized_prompt as previous_prompt,
    choose_correctness_repair as previous_choose,
)

_LOCATION = re.compile(r'(?m)^line\s+\d+:\d+:\s*')
_BLOCKING = {'syntax_error', 'unsolved_goals'}


def _key(issue: dict) -> tuple[str, str]:
    """Compare the *same* Lean diagnostic across shifted source lines."""
    message = _LOCATION.sub('', issue['message'] or '').strip()
    return issue['kind'], re.sub(r'\s+', ' ', message)[:300]


def _partition(errors: Sequence[str], base: int, lo: int, hi: int):
    """Return inside/outside issues. Fail closed for missing source locations."""
    inside, outside = [], []
    for issue in analyze(errors)['issues']:
        no = issue['line']
        if no is None or no < base:
            return None
        (inside if lo <= no-base < hi else outside).append(issue)
    return inside, outside



def _branch_identity(line: str):
    """Identify a Lean branch independently of tactic text after `·`.

    For `· next h =>` and `| case =>`, the branch pattern is part of identity.
    For tactic bullets such as `· simp [...]`, only the exact indentation and
    bullet marker identify the branch; the tactic text is expected to change.
    """
    prefix = line[:len(line) - len(line.lstrip(' \t'))]
    rest = line[len(prefix):]
    if rest.startswith('·'):
        tail = rest[1:].strip()
        if '=>' in tail:
            return ('bullet_header', prefix, tail.split('=>', 1)[0].strip())
        return ('tactic_bullet', prefix, '·')
    if rest.startswith('|') and '=>' in rest:
        return ('case_header', prefix, rest[1:].split('=>', 1)[0].strip())
    return None

def analyze_branch_progress(old_proof: str, new_proof: str, site: Site,
                            definition: str, theorem: str,
                            before_errors: Sequence[str],
                            after_errors: Sequence[str]) -> dict:
    """Audit disappearance of *reported* compiler errors from edited branch.

    This is NOT evidence the branch has been independently proven. The probe
    requires a bounded branch with a stable unedited suffix, an unchanged
    sibling diagnostic, no remaining error in the edited region, and fewer
    overall Lean errors. Unknown locations, malformed sources or changing
    sibling diagnostics do not qualify for final-attempt redirection.
    """
    result = {
        'status': 'not_established', 'reason': '', 'edited_start': site.start,
        'edited_stop_after': None, 'edited_header': site.original.splitlines()[0].strip(),
        'reported_errors_in_edited_before': 0,
        'reported_errors_in_edited_after': None,
        'reported_errors_outside_before': 0,
        'reported_errors_outside_after': None,
        'reported_error_count_before': len(analyze(before_errors)['issues']),
        'reported_error_count_after': len(analyze(after_errors)['issues']),
        'previous_proof_sha16': sha(old_proof), 'current_proof_sha16': sha(new_proof),
        'not_a_formal_branch_proof': True,
    }
    old_lines, new_lines = old_proof.rstrip().splitlines(), new_proof.rstrip().splitlines()
    if site.kind != 'branch' or not site.original.lstrip().startswith('·'):
        result['reason'] = 'Only an explicitly bounded, existing bullet branch qualifies'
        return result
    if site.start < 1 or site.stop > len(old_lines) or not before_errors or not after_errors:
        result['reason'] = 'Missing input or invalid edit boundary'
        return result
    if '\n'.join(old_lines[site.start:site.stop]) != site.original:
        result['reason'] = 'Original source region does not match selected site'
        return result
    prefix = old_lines[:site.start]
    suffix = old_lines[site.stop:]
    replacement_stop = len(new_lines) - len(suffix)
    result['edited_stop_after'] = replacement_stop
    if (new_lines[:site.start] != prefix or new_lines[replacement_stop:] != suffix
            or replacement_stop <= site.start):
        result['reason'] = 'Other proof regions changed or edited branch is empty'
        return result
    old_identity = _branch_identity(old_lines[site.start])
    new_identity = _branch_identity(new_lines[site.start])
    if old_identity is None or new_identity != old_identity:
        result['reason'] = 'Original bullet marker/header identity was not preserved'
        return result
    base = proof_start_line(definition.strip(), theorem.strip())
    old = _partition(before_errors, base, site.start, site.stop)
    new = _partition(after_errors, base, site.start, replacement_stop)
    if old is None or new is None:
        result['reason'] = 'Lean diagnostic has no unambiguous proof-line position'
        return result
    old_in, old_out = old
    new_in, new_out = new
    result.update(
        reported_errors_in_edited_before=len(old_in),
        reported_errors_in_edited_after=len(new_in),
        reported_errors_outside_before=len(old_out),
        reported_errors_outside_after=len(new_out),
    )
    if not old_in or new_in:
        result['reason'] = 'Compiler still reports an error inside the edited branch, or none existed before'
        return result
    if not old_out or not new_out:
        result['reason'] = 'No remaining sibling diagnostic to target'
        return result
    if len(old_in) + len(old_out) <= len(new_in) + len(new_out):
        result['reason'] = 'Total reported Lean errors did not decrease'
        return result
    if Counter(map(_key, old_out)) != Counter(map(_key, new_out)):
        result['reason'] = 'Unedited-region diagnostic changed, so error clearance is ambiguous'
        return result
    if any(x['kind'] in _BLOCKING for x in new_out):
        result['reason'] = 'Remaining syntax or open-goal diagnostics need separate scrutiny'
        return result
    result['status'] = 'reported_errors_cleared_in_edited_region'
    result['reason'] = ('Compiler-reported errors disappeared from the edited bullet; '
                        'the same unedited sibling diagnostics remain. '
                        'This does NOT certify any branch independently.')
    return result


def _enclosing_parent(lines: list[str], index: int) -> int:
    """Return the nearest enclosing earlier case/bullet header or root `by`."""
    indent = len(lines[index]) - len(lines[index].lstrip(' '))
    for j in range(index - 1, 0, -1):
        line = lines[j]
        if not line.strip():
            continue
        parent_indent = len(line) - len(line.lstrip(' '))
        if parent_indent < indent and (line.lstrip().startswith('· ') or
                line.lstrip().startswith('| ')):
            return j
    return 0


def _eligible_sibling(previous: str, definition: str, theorem: str,
                      errors: Sequence[str], attempted_sites: set[tuple],
                      progress: dict) -> Site | None:
    if (progress.get('status') != 'reported_errors_cleared_in_edited_region'
            or progress.get('current_proof_sha16') != sha(previous)):
        return None
    site = select_site(previous, definition, theorem, errors, prefer_branch=True)
    if site is None or site.kind != 'branch' or not site.original.lstrip().startswith('·'):
        return None
    start, stop = progress['edited_start'], progress['edited_stop_after']
    if not (site.stop <= start or site.start >= stop):
        return None
    # Must be a same-level bullet of the existing proof, not a nested child.
    lines = previous.rstrip().splitlines()
    orig_line = lines[start]
    if site.indent != orig_line[:len(orig_line)-len(orig_line.lstrip())]:
        return None
    if _enclosing_parent(lines, start) != _enclosing_parent(lines, site.start):
        return None
    # Restrict the final edit to the only remaining Lean-reported branch.
    base = proof_start_line(definition.strip(), theorem.strip())
    issues = analyze(errors)['issues']
    if not issues or any(i['line'] is None or not (site.start <= i['line']-base < site.stop)
                         for i in issues):
        return None
    key = (site.kind, site.start, site.stop, sha(site.original), diagnostic_fingerprint(errors))
    if key in attempted_sites:
        return None
    return site


def choose_correctness_repair(attempt: int, max_calls: int, previous: str,
                              definition: str, theorem: str, errors: Sequence[str],
                              attempted_sites: set[tuple], *,
                              last_action: str = '', progress: dict | None = None):
    """Override *only* the final call after observed sibling error clearance."""
    if (attempt == max_calls and attempt > 1 and previous and errors and progress
            and last_action == 'branch'):
        sibling = _eligible_sibling(previous, definition, theorem, errors,
                                    attempted_sites, progress)
        if sibling is not None:
            return 'branch', sibling, ('final_progress_preserving_sibling: Lean-reported '
                'errors cleared at the previous edited region; repair the sole '
                'remaining same-level sibling without regenerating the whole proof')
    return previous_choose(attempt, max_calls, previous, definition, theorem,
                           errors, attempted_sites, last_action=last_action)


def localized_prompt(definition: str, theorem: str, proof: str,
                     site: Site, errors: Sequence[str], rejection: str = '',
                     *, final_progress_preserving: bool = False) -> str:
    prompt = previous_prompt(definition, theorem, proof, site, errors, rejection)
    prompt += ('\nSTRUCTURAL OUTPUT RULES (formatting only, not proof hints):\n'
        '- If the selected source begins with a tactic bullet like `· simp ...` (no `=>`), return only the replacement tactic body; do not add a new bullet.\n'
        '- If the selected source begins with a branch header like `· next h =>` or `| case =>`, return only its tactic body; do not change or repeat the header.\n'
        '- Preserve relative indentation in multi-line tactic fragments: peer tactics align; nested tactic blocks remain more deeply indented.\n'
        '- Do not add sibling bullets, case headers, declarations, or theorem headers.\n')
    if final_progress_preserving:
        prompt += ('\nFINAL BOUNDED REPAIR: The complete candidate remains Lean-invalid. '
            'Its earlier edited sibling no longer has the previously reported '
            'compiler error, but that fact is NOT a standalone proof certificate. '
            'Preserve all frozen proof lines and repair ONLY the indicated '
            'remaining sibling using Lean-reported local goals and hypotheses. '
            'Do not provide a new whole proof, additional branches, or theorem-specific '
            'guesses. The complete patched theorem will be independently Lean checked.\n')
    return prompt
