"""Stage 3.3.9: multi-goal Lean proof-state parsing and conservative feedback.

This module interprets only text printed by Lean trace_state. It does not
synthesize tactics, theorem-specific lemmas, proof scripts, or a success
verdict. Lean remains the sole authority on proof validity.
"""
from __future__ import annotations

import hashlib
import re
from typing import Any

_DEF = re.compile(r"(?m)^\s*def\s+([A-Za-z_][A-Za-z0-9_']*)\b")
_TURNSTILE = re.compile(r"^\s*⊢\s*(.*)$")
_CASE = re.compile(r"^\s*case\s+(.+?)\s*$")
# Accept Lean-generated display names (e.g. h✝) as data, never as usable tactic names.
_BINDER = re.compile(r"^\s*([^:\s]+)\s*:\s*(\S.*)$")


def function_name(definition: str) -> str | None:
    match = _DEF.search(definition or "")
    return match.group(1) if match else None


def _state_fingerprint(case_name: str | None,
                       hypotheses: list[dict[str, str]],
                       goal: str) -> str:
    normalize = lambda value: " ".join(str(value).split())
    payload = {
        "case": case_name,
        "hypotheses": [
            (h.get("name", ""), normalize(h.get("type", "")))
            for h in hypotheses
        ],
        "goal": normalize(goal),
    }
    canonical = json_dumps(payload)
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def json_dumps(value: Any) -> str:
    # Stable key order and Unicode preservation make state identity reproducible.
    import json
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def _parse_context(lines: list[str], start: int, stop: int) -> list[dict[str, str]]:
    hypotheses: list[dict[str, str]] = []
    for line in lines[start:stop]:
        if not line.strip():
            continue
        if _CASE.match(line):
            continue
        match = _BINDER.match(line)
        if match:
            hypotheses.append({
                "name": match.group(1),
                "type": match.group(2).strip(),
                "source_line": line.strip(),
            })
            continue
        # Lean may wrap a long hypothesis type onto an indented continuation line.
        if hypotheses and line[:1] in {" ", "\t"}:
            hypotheses[-1]["type"] += " " + line.strip()
            hypotheses[-1]["source_line"] += " " + line.strip()
    return hypotheses


def _parse_goal_lines(lines: list[str], turnstile_index: int,
                      next_turnstile: int) -> str:
    first = _TURNSTILE.match(lines[turnstile_index])
    if first is None:
        return ""
    parts = [first.group(1).strip()]
    for line in lines[turnstile_index + 1:next_turnstile]:
        if not line.strip() or _CASE.match(line) or _TURNSTILE.match(line):
            break
        if line.startswith((" ", "\t")):
            parts.append(line.strip())
        else:
            break
    return " ".join(part for part in parts if part).strip()


def parse_goal_states(raw: str) -> list[dict[str, Any]]:
    """Parse every complete Lean `⊢` state in one or more trace messages.

    Case labels are metadata, not unique state IDs: two different goals can
    legitimately share the same printed case label. Each state receives a
    content fingerprint over its case, hypotheses and goal.
    """
    if not raw or "⊢" not in raw:
        return []
    lines = raw.splitlines()
    turnstiles = [i for i, line in enumerate(lines) if _TURNSTILE.match(line)]
    states: list[dict[str, Any]] = []
    previous_turnstile = -1

    for state_index, turnstile_index in enumerate(turnstiles):
        segment_start = previous_turnstile + 1
        case_index = None
        case_name = None
        for i in range(turnstile_index - 1, segment_start - 1, -1):
            match = _CASE.match(lines[i])
            if match:
                case_index = i
                case_name = match.group(1).strip()
                break

        context_start = case_index + 1 if case_index is not None else segment_start
        hypotheses = _parse_context(lines, context_start, turnstile_index)
        next_turnstile = (turnstiles[state_index + 1]
                          if state_index + 1 < len(turnstiles) else len(lines))
        goal = _parse_goal_lines(lines, turnstile_index, next_turnstile)
        if not goal:
            previous_turnstile = turnstile_index
            continue

        raw_start = case_index if case_index is not None else context_start
        raw_end = turnstile_index + 1
        while raw_end < next_turnstile:
            line = lines[raw_end]
            if not line.strip() or _CASE.match(line) or _TURNSTILE.match(line):
                break
            if not line.startswith((" ", "\t")):
                break
            raw_end += 1
        raw_state = "\n".join(lines[raw_start:raw_end]).strip()
        fingerprint = _state_fingerprint(case_name, hypotheses, goal)
        states.append({
            "state_index": state_index,
            "case": case_name,
            "hypotheses": hypotheses,
            "goal": goal,
            "raw_state": raw_state,
            "state_fingerprint": fingerprint,
            "evidence_only": True,
        })
        previous_turnstile = turnstile_index

    return states


def _first_state(raw: str) -> dict[str, Any] | None:
    """Backward-compatible first-state parser."""
    states = parse_goal_states(raw)
    return states[0] if states else None


def _quantified_binders(hypothesis_type: str) -> list[str]:
    """Extract only visibly quantified binder names; this is a textual heuristic."""
    match = re.search(r"∀\s*(.*?),", hypothesis_type, re.S)
    if not match:
        return []
    binder_text = match.group(1)
    parenthesized = re.findall(r"\(\s*([A-Za-z_][A-Za-z0-9_']*)\s*:", binder_text)
    if parenthesized:
        return parenthesized
    first = re.match(r"\s*([A-Za-z_][A-Za-z0-9_']*)", binder_text)
    return [first.group(1)] if first else []


def induction_alignment_audit(hypotheses: list[dict[str, str]],
                              definition: str) -> list[str]:
    """Flag a possible IH/recursive-argument mismatch without claiming a type error.

    This compares printed syntax only. It does not parse Lean expressions or
    establish that an induction hypothesis is unusable.
    """
    name = function_name(definition)
    if not name:
        return []
    facts = []
    for hypothesis in hypotheses:
        hname = str(hypothesis.get("name") or "")
        htype = str(hypothesis.get("type") or "")
        if name not in htype or not (hname.lower().startswith("ih") or "∀" in htype):
            continue
        binders = _quantified_binders(htype)
        if not binders:
            continue
        # Inspect only the left side of the first visible equality in the
        # quantified proposition, after the binder list.
        quantified = re.search(r"∀\s*.*?,\s*(.*)$", htype, re.S)
        if not quantified:
            continue
        conclusion = quantified.group(1)
        # A dependent binder constraint may appear before the conclusion.
        if "→" in conclusion:
            conclusion = conclusion.rsplit("→", 1)[-1].strip()
        lhs = conclusion.split("=", 1)[0]
        call = re.search(rf"\b{re.escape(name)}\b\s+(.+)$", lhs)
        if not call:
            continue
        call_args = call.group(1)
        missing = [binder for binder in binders
                   if not re.search(rf"\b{re.escape(binder)}\b", call_args)]
        if missing:
            facts.append(
                f"Possible induction-hypothesis alignment issue: hypothesis `{hname}` "
                f"quantifies `{', '.join(missing)}`, but the visible recursive call "
                f"`{name}` on the left side is applied to `{call_args.strip()}` and does "
                "not visibly contain those quantified binder(s). This is a textual "
                "heuristic only, not a Lean type error. Check whether the induction "
                "motive actually generalizes the recursive function argument before "
                "reusing this hypothesis."
            )
    return facts


def classify_goal_shape(goal: str, definition: str = "") -> str:
    """Coarse syntax classification; never a proof verdict or tactic prescription."""
    text = str(goal or "")
    if text.count("List.foldl") >= 2 and "=" in text:
        return "list_fold_equality"
    name = function_name(definition)
    if name and re.search(rf"\b{re.escape(name)}\b", text) and "=" in text:
        return "recursive_function_equality"
    if any(op in text for op in ("<", "≤", ">", "≥", "≠")) and not any(
            token in text for token in ("List.", "foldl", "foldr", "map", "filter")):
        return "arithmetic_or_order_relation"
    return "other"


def _analyze_parsed_state(parsed: dict[str, Any], definition: str) -> dict[str, Any]:
    name = function_name(definition)
    goal = parsed["goal"]
    hypotheses = parsed["hypotheses"]
    facts: list[str] = []

    recursive_hypotheses = []
    if name:
        for hypothesis in hypotheses:
            if name in hypothesis["type"] and (
                hypothesis["name"].lower().startswith("ih") or "∀" in hypothesis["type"]
            ):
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

    facts.extend(induction_alignment_audit(hypotheses, definition))
    goal_shape = classify_goal_shape(goal, definition)
    if goal_shape == "list_fold_equality":
        facts.append(
            "Goal shape classification: list_fold_equality. The target visibly compares "
            "fold computations. Treat it as a structural equality unless Lean has reduced "
            "the folds; a purely arithmetic tactic may not address the remaining target."
        )
    elif goal_shape == "arithmetic_or_order_relation":
        facts.append(
            "Goal shape classification: arithmetic_or_order_relation. This is a syntax-based "
            "label only; inspect the actual hypotheses and do not assume every expression "
            "in the target is arithmetic."
        )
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
        "state_index": parsed.get("state_index"),
        "state_fingerprint": parsed.get("state_fingerprint"),
        "function_name": name,
        "case": parsed["case"],
        "goal": goal,
        "hypotheses": hypotheses,
        "goal_contains_recursive_function": goal_has_recursive_call,
        "recursive_hypothesis_names": [h["name"] for h in recursive_hypotheses],
        "list_foldl_occurrences": fold_count,
        "goal_shape": goal_shape,
        "facts": facts,
        "prompt": prompt,
        "raw_state": parsed.get("raw_state", ""),
        "evidence_only": True,
    }


def analyze_goal_states(raw_state: str, definition: str) -> list[dict[str, Any]]:
    """Return a separate audit for every complete Lean state in the trace text."""
    return [_analyze_parsed_state(state, definition)
            for state in parse_goal_states(raw_state)]


def analyze_goal_state(raw_state: str, definition: str) -> dict[str, Any]:
    """Backward-compatible audit of the first complete Lean state."""
    states = analyze_goal_states(raw_state, definition)
    if states:
        result = dict(states[0])
        result["reported_state_count"] = len(states)
        return result
    return {
        "status": "no_complete_lean_state",
        "state_index": None,
        "state_fingerprint": None,
        "function_name": function_name(definition),
        "case": None,
        "goal": None,
        "facts": [],
        "prompt": "",
        "reported_state_count": 0,
        "evidence_only": True,
    }


def append_goal_state_feedback(prompt: str, raw_state: str,
                               definition: str) -> tuple[str, dict[str, Any]]:
    """Backward-compatible helper that appends the first audit and raw trace."""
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
