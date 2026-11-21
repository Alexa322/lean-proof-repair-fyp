"""Stage 3.3.7: conservative, multi-error Lean evidence for Opus.

Only compiler diagnostics and actual Lean trace_state results are used.  No
proof tactics, helper lemmas, theorem-specific templates or success verdicts
are generated here.  An error-time state and a pre-tactic state are explicitly
identified as different observations.
"""
from __future__ import annotations

import re
from typing import Any

from lean_diagnostics_stage2_1 import analyze
from stage336_goal_feedback import analyze_goal_state

MAX_ISSUES_IN_PROMPT = 6
MAX_PROBE_ATTEMPTS = 4
MAX_DISTINCT_STATES = 2

_MISMATCH = re.compile(
    r'(?:The argument\s+[^\n]+\s+)?has type\s*\n\s*(?P<given>.+?)\s*\n'
    r'but is expected to have type\s*\n\s*(?P<expected>.+?)(?:\s*\n|\Z)',
    re.S,
)


def _terms_after_foldl(text: str) -> list[dict[str, str]]:
    """Extract three *textual* application atoms from visible List.foldl calls.

    Does not parse Lean, prove convertibility, or infer semantic equality.
    If the textual shape cannot be read unambiguously, omit it.
    """
    def term(source: str, start: int) -> tuple[str | None, int]:
        n = len(source)
        while start < n and source[start].isspace():
            start += 1
        if start >= n:
            return None, start
        if source[start] == '(':
            depth = 0
            for i in range(start, n):
                if source[i] == '(':
                    depth += 1
                elif source[i] == ')':
                    depth -= 1
                    if depth == 0:
                        return source[start:i+1], i+1
            return None, n
        match = re.match(r"[\w\u2070-\u209F'.]+", source[start:])
        if not match:
            return None, start
        return match.group(), start + len(match.group())

    found = []
    for m in re.finditer(r'\bList\.foldl\b', text):
        cursor = m.end()
        args: list[str] = []
        for _ in range(3):
            arg, cursor = term(text, cursor)
            if not arg:
                break
            args.append(arg)
        if len(args) == 3:
            found.append({'function': args[0], 'accumulator': args[1], 'list': args[2]})
    return found


def analyze_term_shapes(audit: dict[str, Any]) -> list[str]:
    """Compare displayed function/accumulator atoms, without making a proof."""
    if audit.get('status') != 'lean_state_analyzed':
        return []
    recursive = set(audit.get('recursive_hypothesis_names', []))
    if not recursive:
        return []
    goal = audit.get('goal') or ''
    goal_folds = _terms_after_foldl(goal)
    facts = []
    for h in audit.get('hypotheses', []):
        if h['name'] not in recursive:
            continue
        ih_folds = _terms_after_foldl(h['type'])
        if len(ih_folds) != 1 or not goal_folds:
            continue
        hfold = ih_folds[0]
        # Only compare same function/list terms, to prevent misleading differences.
        for gfold in goal_folds[:2]:
            if (hfold['function'] != gfold['function']
                    or hfold['list'] != gfold['list']):
                continue
            if hfold['accumulator'] != gfold['accumulator']:
                facts.append(
                    f"Visible `List.foldl` accumulator syntax differs: hypothesis "
                    f"`{h['name']}` displays `{hfold['accumulator']}`, whereas the "
                    f"current goal displays `{gfold['accumulator']}`. Quantified "
                    "variables can be instantiated; this is a textual comparison "
                    "only, not a proof of mismatch or a proposed rewrite."
                )
    return list(dict.fromkeys(facts))


def compiler_issues(errors: list[str]) -> list[dict[str, Any]]:
    """Keep actual compiler data with parsed types; never invent a goal."""
    data = analyze(errors)
    results = []
    for item in data.get('issues', []):
        message = str(item.get('message') or '')
        mismatch = _MISMATCH.search(message)
        results.append({
            'kind': item.get('kind'), 'line': item.get('line'),
            'column': item.get('column'), 'case': item.get('case'),
            'compiler_goal': item.get('goal'),
            'compiler_hypotheses': item.get('hypotheses', []),
            'actual_type': mismatch.group('given').strip() if mismatch else None,
            'expected_type': mismatch.group('expected').strip() if mismatch else None,
            'message': message,
        })
    return results


def ordered_probe_issues(issues: list[dict[str, Any]], preferred_message: str | None = None) -> list[tuple[int, dict[str, Any]]]:
    """Prioritize the requested failure, then different real error locations.

    All compiler issues remain available regardless of probe eligibility.
    """
    scored = []
    seen = set()
    for idx, issue in enumerate(issues):
        line = issue.get('line')
        if not isinstance(line, int) or line < 1 or issue.get('kind') == 'redundant_tactic':
            continue
        if line in seen:
            continue
        seen.add(line)
        priority = (0 if preferred_message and issue['message'] == preferred_message else
                    1 if issue.get('kind') == 'unsolved_goals' else
                    2 if issue.get('kind') == 'type_mismatch' else
                    3)
        scored.append((priority, idx, issue))
    scored.sort(key=lambda row: (row[0], row[1]))
    return [(idx, issue) for _, idx, issue in scored[:MAX_PROBE_ATTEMPTS]]


def make_probe_record(issue_index: int, issue: dict[str, Any], raw_state: str,
                      definition: str) -> dict[str, Any]:
    audit = analyze_goal_state(raw_state, definition)
    extra = analyze_term_shapes(audit)
    facts = list(dict.fromkeys((audit.get('facts') or []) + extra))
    compiler_goal = issue.get('compiler_goal')
    probed_goal = audit.get('goal')
    # Different source stages: never present the earlier trace as the error-time goal.
    same_goal_text = bool(compiler_goal and probed_goal
                          and ' '.join(compiler_goal.split()) == ' '.join(probed_goal.split()))
    return {
        'issue_index': issue_index, 'error_line': issue.get('line'),
        'error_kind': issue.get('kind'), 'compiler_case': issue.get('case'),
        'compiler_goal': compiler_goal, 'probe_timing': 'before_reported_tactic',
        'probe_case': audit.get('case'), 'pre_tactic_goal': probed_goal,
        'pre_tactic_hypotheses': audit.get('hypotheses', []),
        'goal_text_matches_compiler': same_goal_text if compiler_goal else None,
        'facts': facts, 'raw_lean_state': raw_state, 'evidence_only': True,
        'state_status': audit.get('status'),
    }


def format_prompt_evidence(issues: list[dict[str, Any]],
                           records: list[dict[str, Any]]) -> str:
    """Explain provenance and include the source evidence; not proof instructions."""
    lines = [
        'STAGE 3.3.7 ERROR-ALIGNED LEAN EVIDENCE (diagnostic only; NOT a proof):',
        'Each Lean trace_state below was inserted BEFORE a tactic; it is NOT automatically',
        'the goal at the error point AFTER tactics ran. Compiler errors are reported separately.',
        'No missing goal, hypothesis, case, or type is inferred from a different point in time.',
    ]
    for i, issue in enumerate(issues[:MAX_ISSUES_IN_PROMPT]):
        lines.append(f"\nCOMPILER ISSUE {i+1}: {issue.get('kind')} at line {issue.get('line')}, column {issue.get('column')}")
        if issue.get('case'):
            lines.append('Lean error-reported case: ' + str(issue['case']))
        if issue.get('compiler_goal'):
            lines.append('Lean error-reported goal AFTER tactics:\n' + issue['compiler_goal'])
        if issue.get('actual_type') and issue.get('expected_type'):
            lines.append('Lean type mismatch: actual type `' + issue['actual_type']
                         + '`, expected type `' + issue['expected_type'] + '`.')
        # Original compiler message is provided without generation or paraphrase.
        lines.append('Verbatim compiler error:\n' + str(issue.get('message') or '')[:1200])
    if len(issues) > MAX_ISSUES_IN_PROMPT:
        lines.append(f'\n{len(issues)-MAX_ISSUES_IN_PROMPT} additional diagnostics omitted from prompt; preserved in JSON.')
    lines.append('\nACTUAL LEAN PRE-TACTIC STATE PROBES:')
    if not records:
        lines.append('(None available. No Lean proof state is invented.)')
    for record in records:
        lines.append(
            f"\nFor compiler issue {record['issue_index'] + 1}: source line "
            f"{record['error_line']}; Lean-reported case from PRE-tactic probe "
            f"{record.get('probe_case') or '(not printed)'}"
        )
        if record.get('compiler_goal') and not record['goal_text_matches_compiler']:
            lines.append('The compiler failure goal and this BEFORE-tactic goal are different;'
                         ' treat them as different states, not as interchangeable targets.')
        lines.append('Verbatim Lean trace_state BEFORE tactic:\n' + record['raw_lean_state'].strip()[:2400])
        for fact in record['facts'][:5]:
            lines.append('- ' + fact)
    lines.append('\nAll mathematical proof tactics must be independently chosen by Opus.'
                 ' The usual full Lean verification determines validity.')
    return '\n'.join(lines)
