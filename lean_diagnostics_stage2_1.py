"""Lean diagnostic classification and conservative goal extraction (Stage 2.1).

Input: the error strings returned by existing ``test.verify``. The only goals
reported here are the ones actually printed by Lean. This module does NOT query
the interactive proof state and does NOT manufacture an induction hypothesis.

The module is intentionally standard-library-only, offline-testable, and has no
model calls, Lean invocations, or filesystem side effects.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import re
from typing import Sequence

_POS = re.compile(r"^line\s+(\d+):(\d+):\s*", re.I)
_CASE = re.compile(r"^\s*case\s+([^\n]+?)\s*$")
_GOAL = re.compile(r"^\s*⊢\s*(.*)$")
_BINDER = re.compile(r"^\s*([\w'✝⁽⁾₀-₉]+(?:\s+[\w'✝⁽⁾₀-₉]+)*)\s*:\s*(\S.*)$")

# Ordered from specific to broad. Rules never automatically modify a proof.
_RULES = (
    ("environment", r"incompatible header|failed to read file.*\.olean|unknown package|Lean command failed|Lean timed out|command not found|no such file or directory.*lean", "Check Lean project/toolchain before another model request"),
    ("excess_heartbeat", r"maximum number of heartbeats|deterministic\) timeout|heartbeat.*exceeded", "Reduce expensive unfolding or automation; inspect which tactic times out"),
    ("termination_syntax", r"parameters bound in `termination_by`|termination_by.*no longer expects the function name", "Lean 4.6+ `termination_by` specifies a measure directly, without the function name or bound function arguments"),
    ("termination", r"failed to prove termination|failed to infer structural recursion|fail to show termination", "Identify a decreasing measure and discharge its decrease obligations"),
    ("unnecessary_intro", r"Tactic `introN` failed: There are no additional binders", "The theorem parameters are already in local context; the initial `intro` cannot introduce them"),
    ("simp_no_progress", r"[`'‘]?simp[`'’]? made no progress", "The simplification step did not change the goal; inspect the exact current goal and avoid repeating the same tactic"),
    ("arithmetic_goal", r"omega could not prove the goal", "Inspect the arithmetic assumptions, including boolean `decide` conditions, before retrying arithmetic automation"),
    ("redundant_tactic", r"No goals to be solved", "A prior tactic already closed the goal; examine unnecessary later commands"),
    ("unknown_identifier", r"Unknown (?:identifier|constant|tactic|namespace)", "Check the exact name, namespace and version of the referenced declaration"),
    ("rewrite_failed", r"Tactic [`'‘]?rewrite|Did not find an occurrence of the pattern", "Compare the rewrite pattern with the current goal and hypotheses"),
    ("type_mismatch", r"Application type mismatch|type mismatch|has type.*but is expected", "Compare the provided term's type with the expected type"),
    ("unsolved_goals", r"unsolved goals?|unsolved goals remain|goals remaining", "Focus on an open goal, with its local hypotheses"),
    ("tactic_failed", r"Tactic [`'‘]?\w+.*failed|tactic .*failed", "Inspect the failing tactic and current goal"),
    ("syntax_error", r"unexpected token|expected token|parser error|unexpected end of input", "Fix the syntax while preserving the theorem and function"),
)


@dataclass(frozen=True)
class Issue:
    kind: str
    line: int | None
    column: int | None
    message: str
    goal: str | None
    case: str | None
    hypotheses: list[str]
    repair_focus: str


def _classify(message: str) -> tuple[str, str]:
    for kind, pattern, action in _RULES:
        if re.search(pattern, message, re.I | re.S):
            return kind, action
    return "other", "Use Lean's compiler feedback to choose the next proof step"


def _extract_reported_goal(message: str) -> tuple[str | None, str | None, list[str]]:
    """Only extract proof states explicitly *printed* by Lean diagnostics.

    When several goals are present in one error, take the last reported one,
    which usually corresponds to the failing tactic. The full compiler message
    remains available in raw logs; this is a concise view, not lossless parsing.
    """
    lines = message.splitlines()
    goal_positions = [i for i, line in enumerate(lines) if _GOAL.match(line)]
    if not goal_positions:
        return None, None, []
    gi = goal_positions[-1]
    start = 0
    case = None
    for i in range(gi - 1, -1, -1):
        m = _CASE.fullmatch(lines[i])
        if m:
            case = m.group(1).strip()
            start = i + 1
            break
    # If no case label appears, avoid falsely treating an explanatory message as
    # hypotheses. Only accept a contiguous binder block just before the turnstile.
    hypotheses = []
    for line in reversed(lines[start:gi]):
        m = _BINDER.match(line)
        if m and not re.match(r"^\s*(?:line\s+\d+:|error:|warning:)", line, re.I):
            hypotheses.append(line.strip())
        elif line.strip():
            if hypotheses:
                break
    hypotheses.reverse()
    # Continuation lines, when available, belong to goal only until a fresh
    # diagnostic header or another case/goal marker starts.
    goal_lines = [lines[gi].strip()]
    for line in lines[gi + 1:]:
        if not line.strip() or _CASE.match(line) or _GOAL.match(line) or _POS.match(line):
            break
        if line.startswith((' ', '\t')):
            goal_lines.append(line.strip())
        else:
            break
    goal = " ".join(goal_lines).strip()
    return goal[:1000], case, hypotheses[-12:]


def analyze(errors: Sequence[str]) -> dict:
    """Create JSON-serializable issue records for one Lean verification call."""
    issues: list[Issue] = []
    by_type: dict[str, int] = {}
    for raw in errors:
        msg = str(raw).strip()
        if not msg:
            continue
        pos = _POS.match(msg)
        line, column = (int(pos.group(1)), int(pos.group(2))) if pos else (None, None)
        kind, focus = _classify(msg)
        goal, case, hypotheses = _extract_reported_goal(msg)
        issues.append(Issue(kind, line, column, msg, goal, case, hypotheses, focus))
        by_type[kind] = by_type.get(kind, 0) + 1
    return {
        "status": "errors" if issues else "no_reported_errors",
        "issue_count": len(issues),
        "by_type": by_type,
        "compiler_reported_goals": sum(i.goal is not None for i in issues),
        "goal_source": "Lean compiler error text only; not a complete interactive tactic-state query",
        "issues": [asdict(issue) for issue in issues],
    }


def is_infrastructure_failure(errors: Sequence[str]) -> bool:
    """Avoid wasting paid Opus calls when Lean cannot execute reliably."""
    a = analyze(errors)
    return any(x["kind"] == "environment" for x in a["issues"])


def for_opus(errors: Sequence[str], *, max_chars: int = 6500) -> str:
    """Generate concise grounded feedback; retain verbatim diagnostic excerpts.

    On an empty error list, make clear that this is the initial proof attempt.
    """
    if not errors:
        return "(No previous Lean proof failure; this is the initial attempt.)"
    a = analyze(errors)
    lines = [
        "STRUCTURED LEAN COMPILER FEEDBACK (NOT a prewritten proof):",
        "Goal/context information below is reported by Lean, not invented.",
    ]
    for index, issue in enumerate(a["issues"][:5], 1):
        lines.append(f"\nIssue {index}: {issue['kind']}")
        if issue["line"] is not None:
            lines.append(f"Location: line {issue['line']}, column {issue['column']}")
        lines.append(f"Focus: {issue['repair_focus']}")
        if issue["case"]:
            lines.append(f"Lean case: {issue['case']}")
        if issue["hypotheses"]:
            lines.append("Lean-reported hypotheses:\n" + "\n".join(issue["hypotheses"]))
        if issue["goal"]:
            lines.append("Lean-reported goal: " + issue["goal"])
        # Original compiler text, not a paraphrase; redact only by length.
        lines.append("Original Lean diagnostic:\n" + issue["message"][:2400])
    if len(a["issues"]) > 5:
        lines.append(f"\n{len(a['issues']) - 5} additional diagnostics omitted from this prompt; saved in run logs.")
    full = "\n".join(lines)
    if len(full) > max_chars:
        full = full[:max_chars] + "\n[Feedback truncated for token budget; full text remains in logs.]"
    return full
