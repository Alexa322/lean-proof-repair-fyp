"""Stage 3.3.11 compiler-context diagnostics.

This module turns *actual* Lean compiler messages into cautious feedback.
It never creates proof states, supplies tactics, or decides theorem validity.
"""
from __future__ import annotations

import re
from typing import Any

from lean_diagnostics_stage2_1 import analyze


def _compact(value: str, limit: int = 1200) -> str:
    return re.sub(r"\s+", " ", str(value or "")).strip()[:limit]


def analyze_termination_context(definition: str, proof: str,
                                errors: list[str]) -> dict[str, Any]:
    """Classify only diagnostic patterns visibly present in Lean output."""
    parsed = analyze(list(errors)).get("issues", [])
    joined = "\n".join(str(x) for x in errors)
    low = joined.lower()
    proof_low = (proof or "").lower()
    items: list[dict[str, Any]] = []

    def add(kind: str, message: str, evidence: str = "") -> None:
        key = (kind, message)
        if any((x["kind"], x["message"]) == key for x in items):
            return
        items.append({
            "kind": kind,
            "message": message,
            "compiler_evidence": _compact(evidence) if evidence else "",
            "evidence_only": True,
        })

    # Exact compiler feedback is retained; advice is about checking the context,
    # not a supplied proof step.
    for issue in parsed:
        message = str(issue.get("message") or "")
        lowered = message.lower()
        if "invalid coercion notation" in lowered:
            add(
                "coercion_expected_type_missing",
                "Lean could not determine the expected type for coercion notation. "
                "Do not repeat the same coercion form without resolving the expected type.",
                message,
            )
        if "unknown constant" in lowered or "unknown identifier" in lowered or "unknown tactic" in lowered:
            names = re.findall(r"Unknown (?:constant|identifier|tactic)\s+[`'‘]?([^`'’\n]+)", message, re.I)
            if names:
                for name in names:
                    add(
                        "name_unavailable",
                        f"Lean reports `{name.strip()}` is unavailable under the current imports/Lean environment. "
                        "Do not reuse that name as though it were established.",
                        message,
                    )
            else:
                add(
                    "name_unavailable",
                    "A referenced name is unavailable under the current imports/Lean environment. "
                    "Do not reuse that name as though it were established.",
                    message,
                )
        if "type mismatch" in lowered or "could not unify the conclusion" in lowered or "application type mismatch" in lowered:
            add(
                "application_or_type_mismatch",
                "Lean reports that the supplied expression's type/conclusion does not match "
                "the current goal. Compare the actual and expected types; do not apply the "
                "same expression directly unless its conclusion matches the target.",
                message,
            )
        if "contradiction" in lowered and "failed" in lowered:
            add(
                "contradiction_not_established",
                "The compiler says contradiction did not close this goal. Do not assume the "
                "displayed context contains contradictory hypotheses.",
                message,
            )
        if "rfl" in lowered and ("not definitionally equal" in lowered or "rfl failed" in lowered):
            add(
                "not_definitionally_equal",
                "Lean reports that the two sides are not definitionally equal. Do not rely "
                "on reflexivity without a compiler-supported definitional reduction.",
                message,
            )
        if "could not split an `if` or `match` expression" in lowered:
            add(
                "split_target_not_present",
                "Lean reports no splittable if/match expression in the current goal. "
                "Do not repeat the same split request at this goal.",
                message,
            )
        if "omega could not prove" in lowered or "linarith failed" in lowered:
            add(
                "arithmetic_goal_unresolved",
                "Arithmetic automation did not prove the reported target. Re-check the exact "
                "assumptions and target; do not infer missing bounds.",
                message,
            )
        if "simp made no progress" in lowered or "`simp` made no progress" in lowered:
            add(
                "simplifier_no_progress",
                "The reported simplification made no change. Do not repeat it unchanged "
                "without a new rewrite or reduction basis.",
                message,
            )

    # Pattern-binder cautions are grounded in the compiler's printed context.
    generated_pattern_names = set(re.findall(r"\bpy_[A-Za-z0-9_']+\b", joined))
    source_parameters = set(re.findall(r"\(\s*([A-Za-z_][A-Za-z0-9_']*)\s*:\s*[^)]*\)", definition))
    if generated_pattern_names and source_parameters:
        context_hypotheses = [
            str(h)
            for issue in parsed
            for h in (issue.get("hypotheses") or [])
        ]
        context_text = "\n".join(context_hypotheses)
        has_reported_relation = any(
            "=" in hypothesis
            and any(re.search(rf"\b{re.escape(param)}\b", hypothesis) for param in source_parameters)
            and any(re.search(rf"\b{re.escape(name)}\b", hypothesis) for name in generated_pattern_names)
            for hypothesis in context_hypotheses
        )
        claims = re.findall(r"\bhave\s+\w+\s*:\s*(.+?)\s*:=\s*by\b", proof or "")
        asserted_relation = any(
            any(re.search(rf"\b{re.escape(param)}\b", claim) for param in source_parameters)
            and any(re.search(rf"\b{re.escape(name)}\b", claim) for name in generated_pattern_names)
            for claim in claims
        )
        if asserted_relation and not has_reported_relation:
            add(
                "unverified_pattern_variable_relation",
                "A proof attempt asserted a relation between a source parameter and generated "
                "pattern variables, but the reported context does not show that equality. "
                "Do not assume the relation merely from variable names.",
                "Attempted equality: " + "; ".join(claims[:2]),
            )
        elif not has_reported_relation and context_hypotheses:
            add(
                "pattern_relation_not_reported",
                "The Lean-reported context contains both source parameters and generated "
                "pattern variables but no displayed equality relating them. Do not invent "
                "such a relationship; use only relations actually present or definitional.",
                context_text[:1000],
            )

    return {
        "issue_count": len(items),
        "issues": items,
        "compiler_issue_count": len(parsed),
        "evidence_only": True,
        "not_a_proof_verdict": True,
    }


def format_termination_context_feedback(audit: dict[str, Any]) -> str:
    if not audit or not audit.get("issues"):
        return (
            "STAGE 3.3.11 CONTEXT CHECK: no additional compiler-context pattern was "
            "classified. Use only the exact Lean diagnostics and contexts shown above."
        )
    lines = [
        "STAGE 3.3.11 COMPILER-CONTEXT FEEDBACK "
        "(derived from actual Lean diagnostics; NOT proof steps):"
    ]
    for item in audit["issues"]:
        lines.append(f"- {item['kind']}: {item['message']}")
        if item.get("compiler_evidence"):
            lines.append("  Lean evidence: " + item["compiler_evidence"])
    lines.append(
        "These observations do not supply a proof, missing hypothesis, theorem name, "
        "or tactic. Do not invent relationships or declarations absent from Lean's context."
    )
    return "\n".join(lines)
