"""Stage 3.3.9: multi-goal, error-aligned Lean evidence for Opus.

Only compiler diagnostics and actual Lean trace_state results are used. No
proof tactics, helper lemmas, theorem-specific templates or success verdicts
are generated here. Distinct goals are identified by their printed context
and target, not by a case label alone.
"""
from __future__ import annotations

import hashlib
import re
from typing import Any

from lean_diagnostics_stage2_1 import analyze
from stage339_goal_feedback import analyze_goal_state, analyze_goal_states

MAX_ISSUES_IN_PROMPT = 6
MAX_PROBE_ATTEMPTS = 4
MAX_DISTINCT_STATES = 4
MAX_RAW_STATE_CHARS = 5000

_MISMATCH = re.compile(
    r'(?:The argument\s+[^\n]+\s+)?has type\s*\n\s*(?P<given>.+?)\s*\n'
    r'but is expected to have type\s*\n\s*(?P<expected>.+?)(?:\s*\n|\Z)',
    re.S,
)


def _terms_after_foldl(text: str) -> list[dict[str, str]]:
    """Extract textual application atoms from visible List.foldl calls only."""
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
    """Compare displayed function/accumulator atoms; never infer convertibility."""
    if audit.get('status') != 'lean_state_analyzed':
        return []
    recursive = set(audit.get('recursive_hypothesis_names', []))
    if not recursive:
        return []
    goal_folds = _terms_after_foldl(audit.get('goal') or '')
    facts = []
    for h in audit.get('hypotheses', []):
        if h['name'] not in recursive:
            continue
        ih_folds = _terms_after_foldl(h['type'])
        if len(ih_folds) != 1 or not goal_folds:
            continue
        hfold = ih_folds[0]
        for gfold in goal_folds[:2]:
            if hfold['list'] != gfold['list']:
                continue
            function_differs = hfold['function'] != gfold['function']
            if function_differs:
                facts.append(
                    f"Visible `List.foldl` function syntax differs: hypothesis "
                    f"`{h['name']}` displays `{hfold['function']}`, whereas the "
                    f"current goal displays `{gfold['function']}`. This is a "
                    "textual comparison only; Lean definitional equality is not assessed."
                )
            if hfold['accumulator'] != gfold['accumulator']:
                suffix = (
                    " The displayed fold functions also differ, so this comparison "
                    "must not be treated as a semantic mismatch."
                    if function_differs else ""
                )
                facts.append(
                    f"Visible `List.foldl` accumulator syntax differs: hypothesis "
                    f"`{h['name']}` displays `{hfold['accumulator']}`, whereas the "
                    f"current goal displays `{gfold['accumulator']}`. Quantified "
                    "variables can be instantiated; this is a textual comparison "
                    "only, not a proof of mismatch or a proposed rewrite."
                    + suffix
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


def ordered_probe_issues(issues: list[dict[str, Any]],
                         preferred_message: str | None = None) -> list[tuple[int, dict[str, Any]]]:
    """Prioritize actual positioned issues; one probe per source line.

    Distinct diagnostics on the same line remain in the compiler issue list and
    prompt. One trace_state insertion at that line is sufficient to observe the
    pre-tactic goal stack for that source position.
    """
    scored = []
    seen_lines = set()
    for idx, issue in enumerate(issues):
        line = issue.get('line')
        if not isinstance(line, int) or line < 1 or issue.get('kind') == 'redundant_tactic':
            continue
        if line in seen_lines:
            continue
        seen_lines.add(line)
        priority = (0 if preferred_message and issue['message'] == preferred_message else
                    1 if issue.get('kind') == 'unsolved_goals' else
                    2 if issue.get('kind') == 'type_mismatch' else
                    3)
        scored.append((priority, idx, issue))
    scored.sort(key=lambda row: (row[0], row[1]))
    return [(idx, issue) for _, idx, issue in scored[:MAX_PROBE_ATTEMPTS]]




def classify_compiler_failure(errors: list[str]) -> list[str]:
    """Return conservative labels grounded in actual Lean diagnostics.

    Labels describe visible compiler output; they do not select or prove tactics.
    """
    joined = "\n".join(str(x) for x in errors)
    lowered = joined.lower()
    labels = []
    if re.search(r"rewrite failed|did not find an occurrence|rewrite tactic failed", lowered):
        labels.append("rewrite_target_not_found")
    if re.search(r"maximum number of heartbeats|heartbeat limit|deterministic timeout|tactic.*timed out", lowered):
        labels.append("simplification_or_tactic_timeout")
    if re.search(r"failed to prove termination|termination_by|decreasing_by|failed to show termination", lowered):
        labels.append("termination_obligation")
    if re.search(r"omega could not prove|linarith failed", lowered):
        if "list.foldl" in lowered or "foldl" in lowered:
            labels.append("arithmetic_tactic_on_structural_fold_goal")
        else:
            labels.append("arithmetic_goal_unresolved")
    if re.search(r"unsolved goals|unsolved goal", lowered):
        labels.append("unsolved_goal")
    if re.search(r"unknown identifier|unknown constant|unknown tactic", lowered):
        labels.append("unknown_name_or_tactic")
    if re.search(r"type mismatch|application type mismatch", lowered):
        labels.append("type_mismatch")
    return list(dict.fromkeys(labels))


def format_failure_classification(errors: list[str]) -> str:
    labels = classify_compiler_failure(errors)
    if not labels:
        return "No additional compiler-failure class was identified from the supplied diagnostics."
    return (
        "Compiler-failure classifications (derived only from the supplied Lean messages; "
        "diagnostic labels, not proof instructions):\n- "
        + "\n- ".join(labels)
    )


def _fallback_state_identity(record: dict[str, Any]) -> str:
    payload = {
        "case": record.get("probe_case"),
        "goal": " ".join(str(record.get("pre_tactic_goal") or "").split()),
        "hypotheses": [
            (h.get("name", ""), " ".join(str(h.get("type", "")).split()))
            for h in record.get("pre_tactic_hypotheses", [])
        ],
    }
    import json
    raw = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def probe_state_identity(record: dict[str, Any]) -> str:
    """Stable identity for a printed goal state; case labels alone are not enough."""
    return str(record.get("state_fingerprint") or _fallback_state_identity(record))


def make_probe_records(issue_index: int, issue: dict[str, Any], raw_state: str,
                       definition: str) -> list[dict[str, Any]]:
    """Create one record per complete state printed by Lean for this probe."""
    audits = analyze_goal_states(raw_state, definition)
    records = []
    for audit in audits:
        extra = analyze_term_shapes(audit)
        facts = list(dict.fromkeys((audit.get('facts') or []) + extra))
        compiler_goal = issue.get('compiler_goal')
        probed_goal = audit.get('goal')
        same_goal_text = bool(
            compiler_goal and probed_goal
            and ' '.join(compiler_goal.split()) == ' '.join(probed_goal.split())
        )
        record = {
            'issue_index': issue_index,
            'error_line': issue.get('line'),
            'error_kind': issue.get('kind'),
            'compiler_case': issue.get('case'),
            'compiler_goal': compiler_goal,
            'probe_timing': 'before_reported_tactic',
            'probe_case': audit.get('case'),
            'state_index': audit.get('state_index'),
            'state_fingerprint': audit.get('state_fingerprint'),
            'pre_tactic_goal': probed_goal,
            'pre_tactic_hypotheses': audit.get('hypotheses', []),
            'goal_text_matches_compiler': same_goal_text if compiler_goal else None,
            'facts': facts,
            'raw_lean_state': (audit.get('raw_state') or raw_state)[:MAX_RAW_STATE_CHARS],
            'evidence_only': True,
            'state_status': audit.get('status'),
        }
        record['state_identity'] = probe_state_identity(record)
        records.append(record)
    return records


def make_probe_record(issue_index: int, issue: dict[str, Any], raw_state: str,
                      definition: str) -> dict[str, Any]:
    """Backward-compatible first-state wrapper used by Stage 3.3.7 tests."""
    records = make_probe_records(issue_index, issue, raw_state, definition)
    if records:
        return records[0]
    audit = analyze_goal_state(raw_state, definition)
    return {
        'issue_index': issue_index, 'error_line': issue.get('line'),
        'error_kind': issue.get('kind'), 'compiler_case': issue.get('case'),
        'compiler_goal': issue.get('compiler_goal'),
        'probe_timing': 'before_reported_tactic',
        'probe_case': audit.get('case'),
        'state_index': audit.get('state_index'),
        'state_fingerprint': audit.get('state_fingerprint'),
        'pre_tactic_goal': audit.get('goal'),
        'pre_tactic_hypotheses': audit.get('hypotheses', []),
        'goal_text_matches_compiler': None,
        'facts': audit.get('facts', []),
        'raw_lean_state': raw_state[:MAX_RAW_STATE_CHARS],
        'evidence_only': True,
        'state_status': audit.get('status'),
        'state_identity': probe_state_identity({
            'probe_case': audit.get('case'),
            'pre_tactic_goal': audit.get('goal'),
            'pre_tactic_hypotheses': audit.get('hypotheses', []),
        }),
    }


def format_prompt_evidence(issues: list[dict[str, Any]],
                           records: list[dict[str, Any]]) -> str:
    """Explain provenance and include every selected state as separate evidence."""
    lines = [
        'STAGE 3.3.9 ERROR-ALIGNED MULTI-GOAL LEAN EVIDENCE (diagnostic only; NOT a proof):',
        'Each Lean trace_state below was inserted BEFORE a tactic; it is NOT automatically',
        'the goal at the error point AFTER tactics ran. Compiler errors are reported separately.',
        'No missing goal, hypothesis, case, or type is inferred from a different point in time.',
        'Case labels are not unique goal identifiers. Different goals under the same case are retained separately.',
    ]
    for i, issue in enumerate(issues[:MAX_ISSUES_IN_PROMPT]):
        lines.append(
            f"\nCOMPILER ISSUE {i+1}: {issue.get('kind')} at line "
            f"{issue.get('line')}, column {issue.get('column')}"
        )
        if issue.get('case'):
            lines.append('Lean error-reported case: ' + str(issue['case']))
        if issue.get('compiler_goal'):
            lines.append('Lean error-reported goal AFTER tactics:\n' + issue['compiler_goal'])
        if issue.get('actual_type') and issue.get('expected_type'):
            lines.append('Lean type mismatch: actual type `' + issue['actual_type']
                         + '`, expected type `' + issue['expected_type'] + '`.')
        lines.append('Verbatim compiler error:\n' + str(issue.get('message') or '')[:1200])
    if len(issues) > MAX_ISSUES_IN_PROMPT:
        lines.append(
            f'\n{len(issues)-MAX_ISSUES_IN_PROMPT} additional diagnostics omitted from prompt; preserved in JSON.'
        )

    lines.append('\nACTUAL LEAN PRE-TACTIC STATE PROBES:')
    if not records:
        lines.append('(None available. No Lean proof state is invented.)')
    case_counts: dict[str, int] = {}
    for record in records:
        case = record.get('probe_case')
        if case:
            case_counts[case] = case_counts.get(case, 0) + 1
    for state_no, record in enumerate(records, start=1):
        lines.append(
            f"\nPRE-TACTIC STATE {state_no} (state index {record.get('state_index')}): "
            f"compiler issue {record['issue_index'] + 1}; source line {record['error_line']}; "
            f"Lean-reported case {record.get('probe_case') or '(not printed)'}"
        )
        if record.get('probe_case') and case_counts.get(record['probe_case'], 0) > 1:
            lines.append(
                'This case label has multiple distinct retained goals; treat this as a separate goal state.'
            )
        if record.get('compiler_goal') and not record['goal_text_matches_compiler']:
            lines.append(
                'The compiler failure goal and this BEFORE-tactic goal are different; '
                'treat them as different states, not as interchangeable targets.'
            )
        lines.append(
            'Verbatim Lean trace_state BEFORE tactic:\n'
            + str(record['raw_lean_state']).strip()[:MAX_RAW_STATE_CHARS]
        )
        for fact in record['facts'][:5]:
            lines.append('- ' + fact)

    lines.append(
        '\nAll mathematical proof tactics must be independently chosen by Opus. '
        'The usual full Lean verification determines validity.'
    )
    return '\n'.join(lines)
