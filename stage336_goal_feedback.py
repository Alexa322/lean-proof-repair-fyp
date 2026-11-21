"""Stage 3.3.6: mechanically derived Lean proof-state feedback.

This module interprets only text actually printed by Lean's trace_state probe.
It does not synthesize tactics, theorem-specific lemmas, proof scripts, or a
success verdict. Its output is diagnostic guidance for Opus; the normal Lean
checker remains the sole authority on proof validity.
"""
from __future__ import annotations

import re
from typing import Any

_DEF = re.compile(r"(?m)^\s*def\s+([A-Za-z_][A-Za-z0-9_']*)\b")
_TURNSTILE = re.compile(r"^\s*⊢\s*(.*)$")
_CASE = re.compile(r"^\s*case\s+(.+?)\s*$")
_BINDER = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(\S.*)$")


def function_name(definition: str) -> str | None:
    match = _DEF.search(definition or "")
    return match.group(1) if match else None


def _first_state(raw: str) -> dict[str, Any] | None:
    """Read the first complete `case ... ⊢ ...` state from Lean trace output."""
    if not raw or "⊢" not in raw:
        return None
    lines = raw.splitlines()
    turnstile_index = next((i for i, line in enumerate(lines) if _TURNSTILE.match(line)), None)
    if turnstile_index is None:
        return None

    case_name = None
    context_start = 0
    for i in range(turnstile_index - 1, -1, -1):
        match = _CASE.match(lines[i])
        if match:
            case_name = match.group(1).strip()
            context_start = i + 1
            break

    hypotheses: list[dict[str, str]] = []
    for line in lines[context_start:turnstile_index]:
        match = _BINDER.match(line)
        if match:
            hypotheses.append({"name": match.group(1), "type": match.group(2).strip(),
                               "source_line": line.strip()})

    goal_parts = [_TURNSTILE.match(lines[turnstile_index]).group(1).strip()]
    for line in lines[turnstile_index + 1:]:
        if not line.strip() or _CASE.match(line) or _TURNSTILE.match(line):
            break
        if line.startswith((" ", "\t")):
            goal_parts.append(line.strip())
        else:
            break
    goal = " ".join(part for part in goal_parts if part).strip()
    if not goal:
        return None
    return {"case": case_name, "hypotheses": hypotheses, "goal": goal}


def analyze_goal_state(raw_state: str, definition: str) -> dict[str, Any]:
    """Extract conservative structural facts from one Lean-reported state."""
    parsed = _first_state(raw_state)
    if parsed is None:
        return {
            "status": "no_complete_lean_state",
            "function_name": function_name(definition),
            "case": None,
            "goal": None,
            "facts": [],
            "prompt": "",
            "evidence_only": True,
        }

    name = function_name(definition)
    goal = parsed["goal"]
    hypotheses = parsed["hypotheses"]
    facts: list[str] = []

    recursive_hypotheses = []
    if name:
        for hypothesis in hypotheses:
            if name in hypothesis["type"] and (hypothesis["name"].lower().startswith("ih")
                                                  or "∀" in hypothesis["type"]):
                recursive_hypotheses.append(hypothesis)

    goal_has_recursive_call = bool(name and re.search(rf"\b{re.escape(name)}\b", goal))
    if recursive_hypotheses and not goal_has_recursive_call:
        labels = ", ".join(h["name"] for h in recursive_hypotheses)
        facts.append(
            f"The current goal contains no visible occurrence of the recursive function `{name}`, "
            f"while hypothesis(es) {labels} mention it. A direct forward rewrite using that induction "
            "hypothesis has no visible left-hand-side match in this displayed state. Re-check the goal "
            "after each preceding tactic; do not repeat an induction-hypothesis rewrite unless "
            "its left-hand side matches a current subexpression."
        )
    elif recursive_hypotheses and goal_has_recursive_call:
        labels = ", ".join(h["name"] for h in recursive_hypotheses)
        facts.append(
            f"The goal and hypothesis(es) {labels} both mention `{name}`. Check the exact "
            "arguments and quantified variables before applying the hypothesis."
        )

    for hypothesis in hypotheses:
        htype = hypothesis["type"]
        hname = hypothesis["name"]
        if re.search(r"\bdecide\s*\(.*\)\s*=\s*(?:true|false)\b", htype):
            facts.append(
                f"`{hname}` is reported as an equality involving `decide` and a Boolean value. "
                "It is not syntactically the underlying proposition; use a valid Lean conversion "
                "rather than treating the Boolean equality as that proposition directly."
            )
        if re.search(r"¬\s*[^\n]*(?:<|≤|>|≥)", htype):
            facts.append(
                f"`{hname}` is a negated order relation: `{htype}`. Preserve its negation and "
                "operand order; do not use it as the corresponding positive comparison."
            )

    fold_count = goal.count("List.foldl")
    if fold_count >= 2 and "=" in goal:
        facts.append(
            f"The current target contains {fold_count} visible `List.foldl` occurrences in an "
            "equality. Arithmetic automation alone does not establish equality of opaque fold "
            "computations; first ensure the fold expressions have been structurally reduced or "
            "related by a valid rewrite."
        )

    # De-duplicate while preserving order; multiple checks can report the same fact.
    facts = list(dict.fromkeys(facts))
    if not facts:
        facts.append(
            "No additional structural mismatch was detected by this conservative audit. "
            "Use the exact goal and hypotheses below; this absence is not evidence of correctness."
        )

    prompt = (
        "LEAN PROOF-STATE APPLICATION AUDIT (mechanically derived from the actual Lean "
        "trace_state below; diagnostic only, not a proof or theorem-specific recipe):\n"
        + "\n".join(f"- {fact}" for fact in facts)
        + "\n\nBefore choosing a tactic, compare its expected target with the current goal and "
          "the exact types of the available hypotheses. Re-evaluate the state after each "
          "successful tactic; compiler feedback from an earlier state can become stale. "
          "Do not add a tactic merely because it appeared in the previous proof."
    )
    return {
        "status": "lean_state_analyzed",
        "function_name": name,
        "case": parsed["case"],
        "goal": goal,
        "hypotheses": hypotheses,
        "goal_contains_recursive_function": goal_has_recursive_call,
        "recursive_hypothesis_names": [h["name"] for h in recursive_hypotheses],
        "list_foldl_occurrences": fold_count,
        "facts": facts,
        "prompt": prompt,
        "evidence_only": True,
    }


def append_goal_state_feedback(prompt: str, raw_state: str, definition: str) -> tuple[str, dict[str, Any]]:
    """Append the derived audit and original Lean state to a model prompt."""
    audit = analyze_goal_state(raw_state, definition)
    if audit["status"] != "lean_state_analyzed":
        return prompt, audit
    combined = (
        prompt.rstrip()
        + "\n\n"
        + audit["prompt"]
        + "\n\nSUPPLEMENTAL RAW LEAN trace_state (verbatim compiler evidence; not a proof):\n"
        + raw_state.strip()
        + "\n"
    )
    return combined, audit
