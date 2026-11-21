"""Stage 3.3.9 proof-state-aware controller diagnostics.

This module classifies observed Lean output and records model strategy history.
It never generates tactics, lemmas, proof templates, or theorem-specific scripts.
All proof candidates remain subject to the complete Lean compiler check.
"""
from __future__ import annotations

import hashlib
import re
from typing import Any, Sequence

from lean_diagnostics_stage2_1 import analyze
from stage334_progress import choose_correctness_repair as _base_choose
from stage339_goal_feedback import (
    classify_goal_shape, function_name, induction_alignment_audit,
)
from stage339_error_feedback import classify_compiler_failure


_TACTIC_NAMES = (
    "induction", "fun_induction", "cases", "rcases", "rintro", "intro",
    "simp_all", "simp", "simpa", "rw", "nth_rewrite", "omega", "linarith",
    "norm_num", "decide", "split", "constructor", "exact", "apply", "aesop",
    "have", "subst", "change", "rfl", "assumption", "tauto",
)


def _normalize_proof(proof: str) -> str:
    return re.sub(r"\s+", " ", (proof or "").strip())


def proof_fingerprint(proof: str) -> str:
    return hashlib.sha256(_normalize_proof(proof).encode("utf-8")).hexdigest()


def tactic_signature(proof: str) -> list[str]:
    """Return a compact syntax-only outline of tactic names in source order."""
    result = []
    for line in (proof or "").splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith(("--", "/-", "*")):
            continue
        if stripped.startswith("|") and "=>" in stripped:
            # Inline tactics after a Lean case header still belong to the tactic outline.
            stripped = stripped.split("=>", 1)[1].strip()
            if not stripped:
                continue
        elif stripped.startswith("·") and len(stripped) > 1:
            # A tactic bullet's body is useful; a bare bullet header is not.
            stripped = stripped[1:].strip()
            if "=>" in stripped:
                stripped = stripped.split("=>", 1)[1].strip()
            if not stripped:
                continue
        elif stripped.startswith("|"):
            continue
        for tactic in _TACTIC_NAMES:
            if re.match(rf"{re.escape(tactic)}(?:\b|\[)", stripped):
                result.append(tactic)
                break
    return result[:24]


def strategy_record(proof: str, *, attempt: int, phase: str,
                    action: str, verdict: str,
                    errors: Sequence[str]) -> dict[str, Any]:
    return {
        "attempt": attempt,
        "phase": phase,
        "action": action,
        "verdict": verdict,
        "proof_sha256": proof_fingerprint(proof),
        "tactic_signature": tactic_signature(proof),
        "failure_classes": classify_compiler_failure(list(errors)),
        "compiler_issue_count": len(analyze(list(errors)).get("issues", [])),
        "evidence_only": True,
    }


def is_repeated_strategy(proof: str, history: Sequence[dict[str, Any]]) -> bool:
    """Detect exact normalized proof replay, not semantic equivalence."""
    fingerprint = proof_fingerprint(proof)
    return any(item.get("proof_sha256") == fingerprint for item in history)


def _issue_goal_audits(errors: Sequence[str], definition: str) -> list[dict[str, Any]]:
    """Build advisory audits from compiler-reported goals and hypotheses only."""
    audits = []
    name = function_name(definition)
    for issue in analyze(list(errors)).get("issues", []):
        goal = issue.get("goal") or ""
        raw_hypotheses = issue.get("hypotheses") or []
        hypotheses = []
        for item in raw_hypotheses:
            match = re.match(r"^\s*([^:\s]+)\s*:\s*(.+)$", str(item), re.S)
            if match:
                hypotheses.append({"name": match.group(1), "type": match.group(2)})
        audits.append({
            "kind": issue.get("kind"),
            "goal_shape": classify_goal_shape(goal, definition),
            "goal": goal,
            "induction_alignment_facts": induction_alignment_audit(hypotheses, definition),
        })
    return audits


def repair_diagnostics(definition: str, errors: Sequence[str]) -> dict[str, Any]:
    """Return labels grounded in compiler messages; no goal is fabricated."""
    issue_audits = _issue_goal_audits(errors, definition)
    alignment = [
        fact for item in issue_audits
        for fact in item["induction_alignment_facts"]
    ]
    goal_shapes = list(dict.fromkeys(
        item["goal_shape"] for item in issue_audits if item["goal_shape"] != "other"
    ))
    return {
        "failure_classes": classify_compiler_failure(list(errors)),
        "goal_shapes": goal_shapes,
        "induction_alignment_warnings": list(dict.fromkeys(alignment)),
        "issue_audits": issue_audits,
        "evidence_only": True,
    }


def append_repair_strategy_feedback(prompt: str, definition: str,
                                    previous_proof: str,
                                    errors: Sequence[str],
                                    history: Sequence[dict[str, Any]] = (),
                                    *, phase: str = "correctness") -> str:
    """Append bounded failure/strategy history, not a proof recipe."""
    audit = repair_diagnostics(definition, errors)
    lines = [
        "\n\nSTAGE 3.3.9 PROOF-STATE-AWARE REPAIR AUDIT "
        "(diagnostic metadata only; it supplies NO tactics or proof steps):",
        "Observed compiler failure classes: "
        + (", ".join(audit["failure_classes"]) or "(none classified)"),
        "Observed goal shapes: "
        + (", ".join(audit["goal_shapes"]) or "(none classified)"),
    ]
    if audit["induction_alignment_warnings"]:
        lines.append("Possible induction-hypothesis alignment warnings:")
        lines.extend("- " + fact for fact in audit["induction_alignment_warnings"])
        lines.append(
            "These are textual heuristics, not Lean type errors. Verify the actual "
            "quantifiers, recursive arguments and target before deciding whether an "
            "induction hypothesis applies."
        )
    if "list_fold_equality" in audit["goal_shapes"]:
        lines.append(
            "A fold-equality target is still a structural list computation. Do not "
            "assume arithmetic automation alone proves equality of unreduced folds."
        )
    if "rewrite_target_not_found" in audit["failure_classes"]:
        lines.append(
            "Lean reports a rewrite target was not found. Check the current target "
            "after preceding tactics; do not repeat a rewrite unless its left-hand "
            "side occurs in the current expression."
        )
    if "simplification_or_tactic_timeout" in audit["failure_classes"]:
        lines.append(
            "Lean reports a heartbeat/timeout failure. Do not blindly repeat the "
            "same broad simplification sequence; reconsider which expression is "
            "being unfolded and whether the current goal has already changed."
        )
    if "termination_obligation" in audit["failure_classes"]:
        lines.append(
            "For termination, compare each actual recursive-call argument with the "
            "declared measure in the compiler's current context. Do not assume a "
            "branch condition proves an index is positive unless Lean supplies it."
        )

    prior = list(history)[-6:]
    if prior:
        lines.append("Previous proof attempts recorded by this run:")
        for item in prior:
            sig = item.get("tactic_signature") or []
            lines.append(
                f"- attempt {item.get('attempt')} ({item.get('phase')}, "
                f"{item.get('action')}): {item.get('verdict')}; "
                f"tactic signature={sig or '(not parsed)'}; "
                f"failure classes={item.get('failure_classes') or []}"
            )
        lines.append(
            "Avoid repeating an already failed tactic sequence without a reasoned "
            "change in proof structure. A reordered copy of the same failed sequence "
            "is not evidence of progress."
        )
    elif previous_proof:
        lines.append(
            "Previous proof is supplied above. Check whether its induction motive, "
            "rewrite targets, and tactic sequence actually match the current goal."
        )
    lines.append(
        "All labels above are advisory syntax/diagnostic analysis. They do not prove "
        "a branch, establish Python/Lean equivalence, or override the Lean compiler."
    )
    return prompt.rstrip() + "\n" + "\n".join(lines) + "\n"


def termination_feedback(definition: str, errors: Sequence[str],
                         previous: str = "") -> str:
    """Provide generic termination-obligation diagnostics without deriving proofs."""
    audit = repair_diagnostics(definition, errors)
    name = function_name(definition) or "(function name unavailable)"
    calls = len(re.findall(rf"\b{re.escape(name)}\b", definition)) if name != "(function name unavailable)" else 0
    lines = [
        "\n\nSTAGE 3.3.9 TERMINATION DIAGNOSTIC AUDIT (not a termination proof):",
        f"Recursive function identifier detected: {name}.",
        f"Visible occurrences of that identifier in the definition: {calls}.",
        "Compiler failure classes: " + (", ".join(audit["failure_classes"]) or "(none classified)"),
        "Use only the actual recursive-call sites and Lean-reported local context. "
        "Do not infer that a midpoint is strictly positive merely because a list is nonempty.",
        "Check the declared measure against every recursive call separately. "
        "A valid shorter-slice argument may use a non-strict lower bound such as zero "
        "together with an upper bound; derive only what the current Lean context supports.",
        "Do not change the translated function, theorem, imports, or declared measure "
        "unless the task explicitly permits it. Lean must verify the complete definition.",
    ]
    if previous:
        lines.append(
            "Previous termination block is included above. Do not repeat its failed "
            "rewrite or arithmetic step unless the current compiler goal is demonstrably different."
        )
    return "\n".join(lines) + "\n"


def choose_correctness_repair(attempt: int, max_calls: int, previous: str,
                              definition: str, theorem: str, errors: Sequence[str],
                              attempted_sites: set[tuple], *,
                              last_action: str = '', progress: dict | None = None):
    """Use a whole-proof reset when compiler evidence flags a possible IH mismatch."""
    audit = repair_diagnostics(definition, errors)
    if audit["induction_alignment_warnings"] and 1 < attempt < max_calls:
        return (
            "whole", None,
            "Possible induction-hypothesis/recursive-argument alignment issue in "
            "Lean-reported compiler context; reconsider the induction motive and "
            "hypothesis instantiation instead of editing one tactic line."
        )
    return _base_choose(
        attempt, max_calls, previous, definition, theorem, errors,
        attempted_sites, last_action=last_action, progress=progress,
    )
