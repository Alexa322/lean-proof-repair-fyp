"""Stage 3.3.11 adaptive termination and context-aware proof controller.

Additive wrapper around Stage 3.3.10. It records termination measures and
classifies compiler-context failures. It does not generate proof terms.
"""
from __future__ import annotations

import hashlib
import re
from typing import Any, Sequence

import stage3310_controller as _base
from lean_diagnostics_stage2_1 import analyze
from stage3311_diagnostics import (
    analyze_termination_context,
    format_termination_context_feedback,
)

_VERSION = "3.3.11"
_FENCE = re.compile(r"```(?:lean|lean4)?\s*(.*?)```", re.I | re.S)
_MEASURE_LINE = re.compile(r"(?m)^\s*termination_by(?:\s+(.+?))?\s*$")
_SIMPLE_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")


def extract_termination_measure(source: str) -> str | None:
    """Extract the explicit measure expression from an Opus proof block."""
    text = (source or "").strip()
    fenced = _FENCE.search(text)
    if fenced:
        text = fenced.group(1)
    lines = text.splitlines()
    for index, line in enumerate(lines):
        match = re.match(r"^\s*termination_by(?:\s+(.*?))?\s*$", line)
        if not match:
            continue
        measure = (match.group(1) or "").strip()
        if not measure:
            for following in lines[index + 1:]:
                candidate = following.strip()
                if not candidate or candidate.startswith("--"):
                    continue
                if candidate.startswith("decreasing_by"):
                    return None
                measure = candidate
                break
        measure = re.split(r"\s+--", measure, maxsplit=1)[0].strip()
        return measure or None
    return None


def normalize_measure(measure: str | None) -> str | None:
    if not measure:
        return None
    # Whitespace normalization only. Do not claim semantic equivalence between
    # distinct Lean expressions.
    return re.sub(r"\s+", " ", measure).strip()


def measure_fingerprint(measure: str | None) -> str | None:
    normalized = normalize_measure(measure)
    if not normalized:
        return None
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()


def _measure_type(definition: str, measure: str | None) -> str | None:
    """Resolve a simple parameter measure's declared type when visible."""
    if not measure or not _SIMPLE_NAME.fullmatch(measure):
        return None
    pattern = re.compile(
        rf"\(\s*{re.escape(measure)}\s*:\s*([^()]+?)\s*\)"
    )
    match = pattern.search(definition or "")
    return match.group(1).strip() if match else None


def measure_reconsideration_evidence(definition: str, proof: str,
                                     errors: Sequence[str]) -> dict[str, Any]:
    """Detect an explicit sizeOf-on-scalar obligation for a simple measure.

    This is a conservative trigger to ask Opus to reconsider the measure. It
    does not declare the measure impossible or select a replacement.
    """
    measure = extract_termination_measure(proof)
    typ = _measure_type(definition, measure)
    joined = "\n".join(str(x) for x in errors)
    size_of_occurrences = len(re.findall(r"\bsizeOf\b", joined))
    size_of_goal = (
        bool(re.search(r"sizeOf\s*\([^\n]+<\s*sizeOf", joined))
        or (size_of_occurrences >= 2 and "omega could not prove" in joined.lower())
    )
    scalar_type = typ in {"Int", "ℤ", "Rat", "Real", "Float"}
    triggered = bool(measure and _SIMPLE_NAME.fullmatch(measure)
                     and scalar_type and size_of_goal)
    return {
        "triggered": triggered,
        "measure": measure,
        "measure_type": typ,
        "evidence": "Lean's reported decrease obligation contains a sizeOf comparison "
                    "for the simple scalar parameter measure." if triggered else "",
        "evidence_only": True,
        "not_a_proof_verdict": True,
    }


def should_localize_termination(attempt: int, max_calls: int,
                                definition: str, previous: str,
                                errors: Sequence[str],
                                history: Sequence[dict[str, Any]] = ()) -> bool:
    """Use a frozen-measure local body repair only when measure evidence permits it.

    The second call is localized only when a compiler-checked prior block exists
    and the current diagnostics do not indicate that the measure itself should
    be reconsidered. The final budget slot remains a whole-proof proposal.
    """
    if attempt != 2 or attempt >= max_calls or not previous or not errors:
        return False
    if not extract_termination_measure(previous):
        return False
    evidence = measure_reconsideration_evidence(definition, previous, errors)
    return not evidence["triggered"]


def measure_history_observations(measure: str | None,
                                 history: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    fingerprint = measure_fingerprint(measure)
    if not fingerprint:
        return []
    result = []
    for item in history:
        if item.get("phase") != "termination":
            continue
        prior_fp = item.get("termination_measure_fingerprint")
        if not prior_fp:
            prior_fp = measure_fingerprint(item.get("termination_measure"))
        if (prior_fp == fingerprint and item.get("lean_checked") is True
                and item.get("lean_verdict") != "passed"):
            result.append({
                "attempt": item.get("attempt"),
                "action": item.get("action"),
                "measure": item.get("termination_measure") or measure,
                "progress_status": item.get("progress_status", "unknown"),
            })
    return result


def record_response(raw_output: str, candidate: str | None, *,
                    attempt: int, phase: str, action: str,
                    errors_before: Sequence[str], rejection: str = "",
                    measure_source: str | None = None) -> dict[str, Any]:
    record = _base.record_response(
        raw_output, candidate, attempt=attempt, phase=phase, action=action,
        errors_before=errors_before, rejection=rejection,
    )
    record["stage_version"] = _VERSION
    if phase == "termination":
        measure = None
        # Prefer the actual Opus response/candidate. A frozen prior block is
        # only a fallback for localized body-only responses that contain no
        # termination_by header.
        for source in (candidate, raw_output, measure_source):
            measure = extract_termination_measure(source or "")
            if measure:
                break
        record["termination_measure"] = measure
        record["termination_measure_fingerprint"] = measure_fingerprint(measure)
    return record


def strategy_record(proof: str, *, attempt: int, phase: str,
                    action: str, verdict: str,
                    errors: Sequence[str],
                    errors_before: Sequence[str] = ()) -> dict[str, Any]:
    record = _base.strategy_record(
        proof, attempt=attempt, phase=phase, action=action, verdict=verdict,
        errors=errors, errors_before=errors_before,
    )
    record["stage_version"] = _VERSION
    if phase == "termination":
        measure = extract_termination_measure(proof)
        record["termination_measure"] = measure
        record["termination_measure_fingerprint"] = measure_fingerprint(measure)
    return record


def termination_feedback(definition: str, errors: Sequence[str],
                         previous: str = "",
                         history: Sequence[dict[str, Any]] = ()) -> str:
    base = _base.termination_feedback(definition, errors, previous, history)
    measure = extract_termination_measure(previous)
    observations = measure_history_observations(measure, history)
    lines = [
        "\nSTAGE 3.3.11 TERMINATION-MEASURE HISTORY "
        "(exact expressions previously submitted; this is bookkeeping, not a measure recommendation):"
    ]
    if measure:
        lines.append(f"Current explicit measure expression: `{measure}`.")
    else:
        lines.append("No explicit termination_by measure was recoverable from the current block.")
    if observations:
        for item in observations[-5:]:
            lines.append(
                f"- Attempt {item.get('attempt')}: measure `{item.get('measure')}`; "
                f"action={item.get('action')}; Lean result={item.get('progress_status')}."
            )
        lines.append(
            "The same normalized measure expression has already appeared in a failed "
            "Lean-checked candidate. This does not prove the measure is invalid. "
            "For a new whole-proof proposal, independently decide whether the measure "
            "itself remains justified; do not repeat it with an unchanged failed argument."
        )
    else:
        lines.append("No earlier failed Lean-checked candidate with this exact measure is recorded.")
    context_audit = analyze_termination_context(definition, previous, list(errors))
    base = base.replace(
        "STAGE 3.3.10 TERMINATION STRATEGY HISTORY",
        "STAGE 3.3.11 TERMINATION STRATEGY HISTORY",
    )
    return (
        base.rstrip() + "\n"
        + "\n".join(lines) + "\n\n"
        + format_termination_context_feedback(context_audit) + "\n"
    )


def choose_correctness_repair(*args, **kwargs):
    return _base.choose_correctness_repair(*args, **kwargs)


def repair_diagnostics(*args, **kwargs):
    result = _base.repair_diagnostics(*args, **kwargs)
    result["stage_version"] = _VERSION
    return result


def is_repeated_strategy(*args, **kwargs):
    return _base.is_repeated_strategy(*args, **kwargs)


def append_repair_strategy_feedback(*args, **kwargs):
    prompt = _base.append_repair_strategy_feedback(*args, **kwargs)
    return prompt.replace(
        "STAGE 3.3.10 ADAPTIVE REPAIR HISTORY",
        "STAGE 3.3.11 ADAPTIVE REPAIR HISTORY",
    )


def assess_progress(*args, **kwargs):
    return _base.assess_progress(*args, **kwargs)


def event_progress_metrics(*args, **kwargs):
    return _base.event_progress_metrics(*args, **kwargs)


def enrich_goal_record(*args, **kwargs):
    result = _base.enrich_goal_record(*args, **kwargs)
    result["stage_version"] = _VERSION
    return result


def repeated_strategy_observations(*args, **kwargs):
    return _base.repeated_strategy_observations(*args, **kwargs)


def termination_measure_metrics(history: Sequence[dict[str, Any]]) -> dict[str, int]:
    measures = [
        item.get("termination_measure_fingerprint")
        or measure_fingerprint(item.get("termination_measure"))
        for item in history
        if item.get("phase") == "termination"
    ]
    measures = [x for x in measures if x]
    return {
        "termination_measure_history_records": len(measures),
        "termination_distinct_measure_count": len(set(measures)),
        "termination_repeated_measure_observations": len(measures) - len(set(measures)),
    }
