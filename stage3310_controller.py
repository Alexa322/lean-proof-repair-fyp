"""Stage 3.3.10 adaptive repair decisions and auditable progress accounting.

This module never creates Lean tactics, lemmas, proof templates, or theorem-specific
proofs. It only compares compiler reports, records Opus-authored candidates, and
chooses between existing whole-proof/localized repair paths. Lean remains the
only proof verifier.
"""
from __future__ import annotations

from collections import Counter
import hashlib
import json
import re
from typing import Any, Sequence

from lean_diagnostics_stage2_1 import analyze
from stage31_controller import diagnostic_fingerprint, sha
from stage31_localized_repair import select_site
from stage339_controller import (
    append_repair_strategy_feedback as _base_append_feedback,
    choose_correctness_repair as _base_choose,
    is_repeated_strategy as _base_is_repeated,
    strategy_record as _base_strategy_record,
    repair_diagnostics as _base_repair_diagnostics,
    tactic_signature,
)
from stage339_error_feedback import classify_compiler_failure
from stage339_goal_feedback import classify_goal_shape, induction_alignment_audit

_VERSION = "3.3.10"


def _issue_rows(errors: Sequence[str]) -> list[dict[str, Any]]:
    return analyze(list(errors)).get("issues", [])


def _issue_key(issue: dict[str, Any]) -> tuple[str, str, str]:
    message = re.sub(r"(?m)^line\s+\d+:\d+:\s*", "", str(issue.get("message") or ""))
    message = re.sub(r"\s+", " ", message).strip()[:500]
    goal = re.sub(r"\s+", " ", str(issue.get("goal") or "")).strip()[:500]
    return str(issue.get("kind") or "other"), goal, message


def diagnostic_snapshot(errors: Sequence[str]) -> dict[str, Any]:
    """Canonical, line-number-insensitive view of actual Lean diagnostics."""
    rows = _issue_rows(errors)
    keys = sorted(_issue_key(row) for row in rows)
    payload = json.dumps(keys, ensure_ascii=False, separators=(",", ":"))
    return {
        "issue_count": len(rows),
        "fingerprint": hashlib.sha256(payload.encode("utf-8")).hexdigest(),
        "failure_classes": classify_compiler_failure(list(errors)),
        "goal_shapes": list(dict.fromkeys(
            classify_goal_shape(row.get("goal") or "") for row in rows
            if row.get("goal") and classify_goal_shape(row.get("goal") or "") != "other"
        )),
        "issues": keys,
        "evidence_only": True,
    }


def assess_progress(before_errors: Sequence[str], after_errors: Sequence[str],
                    *, lean_success: bool = False) -> dict[str, Any]:
    """Compare actual before/after compiler output; never infer proof validity."""
    before = diagnostic_snapshot(before_errors)
    after = diagnostic_snapshot(after_errors)
    if lean_success:
        status = "verified"
    elif not after["issue_count"]:
        status = "inconclusive_no_reported_diagnostics"
    elif not before["issue_count"]:
        status = "new_failure"
    else:
        old_counts = Counter(before["issues"])
        new_counts = Counter(after["issues"])
        cleared = sum((old_counts - new_counts).values())
        added = sum((new_counts - old_counts).values())
        if cleared == 0 and added == 0:
            status = "no_progress"
        elif added == 0 and cleared > 0:
            status = "diagnostics_reduced"
        elif added > 0 and cleared == 0:
            status = "regressed" if after["issue_count"] > before["issue_count"] else "changed_diagnostics"
        elif after["issue_count"] > before["issue_count"]:
            status = "regressed"
        elif after["issue_count"] < before["issue_count"]:
            status = "mixed_change_with_reduction"
        elif after["issue_count"] == before["issue_count"]:
            status = "changed_diagnostics"
        else:
            status = "mixed_change"
    return {
        "status": status,
        "before_issue_count": before["issue_count"],
        "after_issue_count": after["issue_count"],
        "before_fingerprint": before["fingerprint"],
        "after_fingerprint": after["fingerprint"],
        "cleared_diagnostic_instances": max(
            0, sum((Counter(before["issues"]) - Counter(after["issues"])).values())
        ),
        "added_diagnostic_instances": max(
            0, sum((Counter(after["issues"]) - Counter(before["issues"])).values())
        ),
        "evidence_only": True,
        "not_a_proof_verdict": not lean_success,
    }



def repair_diagnostics(definition: str, errors: Sequence[str]) -> dict[str, Any]:
    """Backward-compatible Stage 3.3.9 compiler-only audit.

    Goal-state evidence is enriched separately when actual trace_state records
    are captured; this function never invents missing Lean goals.
    """
    result = _base_repair_diagnostics(definition, errors)
    result["stage_version"] = _VERSION
    result["evidence_only"] = True
    return result


def _candidate_text(raw_output: str, candidate: str | None) -> str:
    return candidate if candidate else (raw_output or "")


def record_response(raw_output: str, candidate: str | None, *,
                    attempt: int, phase: str, action: str,
                    errors_before: Sequence[str], rejection: str = "") -> dict[str, Any]:
    """Record every Opus response, including outputs rejected before Lean."""
    text = _candidate_text(raw_output, candidate)
    signature_source = text
    if phase == "termination" and not signature_source.lstrip().startswith("by"):
        signature_source = "by\n" + signature_source
    sig = tactic_signature(signature_source)
    normalized = re.sub(r"\s+", " ", text.strip())
    output_hash = hashlib.sha256(normalized.encode("utf-8")).hexdigest()
    before = diagnostic_snapshot(errors_before)
    strategy_payload = {
        "phase": phase, "action": action, "tactic_signature": sig,
        "diagnostic_fingerprint": before["fingerprint"],
    }
    strategy_key = hashlib.sha256(json.dumps(
        strategy_payload, sort_keys=True, ensure_ascii=False
    ).encode("utf-8")).hexdigest()
    return {
        "stage_version": _VERSION,
        "attempt": attempt,
        "phase": phase,
        "action": action,
        "response_sha256": output_hash,
        "candidate_sha256": (
            hashlib.sha256(re.sub(r"\s+", " ", candidate.strip()).encode("utf-8")).hexdigest()
            if candidate else None
        ),
        "tactic_signature": sig,
        "strategy_key": strategy_key,
        "diagnostics_before": before["fingerprint"],
        "diagnostic_issue_count_before": before["issue_count"],
        "candidate_accepted_for_lean": candidate is not None,
        "rejection_reason": rejection or None,
        "lean_checked": False,
        "lean_verdict": None,
        "progress_status": "not_checked",
        "evidence_only": True,
    }


def strategy_record(proof: str, *, attempt: int, phase: str,
                    action: str, verdict: str,
                    errors: Sequence[str],
                    errors_before: Sequence[str] = ()) -> dict[str, Any]:
    """Record a Lean-checked strategy with before/after diagnostic fingerprints."""
    record = _base_strategy_record(
        proof, attempt=attempt, phase=phase, action=action,
        verdict=verdict, errors=errors,
    )
    progress = assess_progress(
        errors_before, errors, lean_success=(verdict == "lean_passed")
    )
    signature_source = proof
    if phase == "termination" and not signature_source.lstrip().startswith("by"):
        signature_source = "by\\n" + signature_source
    record["tactic_signature"] = tactic_signature(signature_source)
    record.update({
        "stage_version": _VERSION,
        "diagnostics_before": diagnostic_snapshot(errors_before)["fingerprint"],
        "diagnostics_after": diagnostic_snapshot(errors)["fingerprint"],
        "diagnostic_issue_count_before": diagnostic_snapshot(errors_before)["issue_count"],
        "diagnostic_issue_count_after": diagnostic_snapshot(errors)["issue_count"],
        "progress_status": progress["status"],
        "progress": progress,
        "strategy_key": hashlib.sha256(json.dumps({
            "phase": phase,
            "action": action,
            "tactic_signature": record.get("tactic_signature", []),
            "diagnostics_before": diagnostic_snapshot(errors_before)["fingerprint"],
        }, sort_keys=True).encode("utf-8")).hexdigest(),
        "evidence_only": True,
    })
    return record


def is_repeated_strategy(proof: str, history: Sequence[dict[str, Any]]) -> bool:
    """Only exact normalized proof replay is automatically blocked."""
    return _base_is_repeated(proof, history)


def repeated_strategy_observations(proof: str, phase: str,
                                   errors: Sequence[str],
                                   history: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    """Find same tactic pattern under the same diagnostic state.

    Similar tactic signatures are advisory only: they are NOT automatically
    rejected because different terms/instantiations can share tactic names.
    """
    candidate_sig = tactic_signature(
        proof if phase != "termination" or proof.lstrip().startswith("by") else "by\n" + proof
    )
    diag_fp = diagnostic_snapshot(errors)["fingerprint"]
    matches = []
    for item in history:
        if item.get("phase") != phase:
            continue
        if item.get("progress_status") == "verified":
            continue
        if item.get("tactic_signature") == candidate_sig and item.get("diagnostics_before") == diag_fp:
            matches.append({
                "attempt": item.get("attempt"),
                "action": item.get("action"),
                "progress_status": item.get("progress_status"),
                "tactic_signature": candidate_sig,
            })
    return matches


def append_repair_strategy_feedback(prompt: str, definition: str,
                                    previous_proof: str,
                                    errors: Sequence[str],
                                    history: Sequence[dict[str, Any]] = (),
                                    *, phase: str = "correctness") -> str:
    base = _base_append_feedback(
        prompt, definition, previous_proof, errors, history, phase=phase
    )
    phase_key = "correctness" if phase == "localized_correctness" else phase
    recent = [item for item in history if item.get("phase") == phase_key][-6:]
    lines = [
        "\n\nSTAGE 3.3.10 ADAPTIVE REPAIR HISTORY "
        "(observations only; no proof steps or tactics are supplied):",
    ]
    if not recent:
        lines.append("No previous Lean-checked strategy is recorded for this phase.")
    else:
        for item in recent:
            progress = item.get("progress_status", "unknown")
            sig = item.get("tactic_signature") or []
            lines.append(
                f"- Attempt {item.get('attempt')}: action={item.get('action')}; "
                f"Lean result={item.get('verdict')}; progress={progress}; "
                f"tactic signature={sig or '(not parsed)'}."
            )
        last = recent[-1]
        if last.get("progress_status") == "no_progress":
            lines.append(
                "The last checked candidate produced the same normalized compiler diagnostics. "
                "Do not repeat that unchanged strategy. Choose a materially different proof "
                "structure or a different repair scope; do not merely rename/reorder the same steps."
            )
        elif last.get("progress_status") == "regressed":
            lines.append(
                "The last checked candidate increased the number of compiler diagnostics. "
                "Avoid extending that change. Reconsider the repair scope and use the current "
                "Lean-reported goal/context."
            )
        elif last.get("progress_status") in {"diagnostics_reduced", "mixed_change_with_reduction"}:
            lines.append(
                "The last candidate reduced the number of reported diagnostics. Preserve "
                "verified source regions where possible, but remember that fewer errors do "
                "not prove any branch or theorem."
            )
    lines.append(
        "The controller's strategy labels are bookkeeping only. Independently choose all "
        "mathematical proof steps; Lean's complete theorem check remains authoritative."
    )
    return base.rstrip() + "\n" + "\n".join(lines) + "\n"


def termination_feedback(definition: str, errors: Sequence[str],
                         previous: str = "",
                         history: Sequence[dict[str, Any]] = ()) -> str:
    from stage339_controller import termination_feedback as base_termination_feedback
    base = base_termination_feedback(definition, errors, previous)
    recent = [item for item in history if item.get("phase") == "termination"][-4:]
    lines = [
        "\nSTAGE 3.3.10 TERMINATION STRATEGY HISTORY "
        "(compiler-derived progress only; no decrease proof is supplied):"
    ]
    if not recent:
        lines.append("No prior termination strategy response is recorded.")
    else:
        for item in recent:
            progress = item.get("progress_status", "unknown")
            lines.append(
                f"- Attempt {item.get('attempt')}: {item.get('action')}; "
                f"progress={progress}; signature={item.get('tactic_signature') or []}."
            )
        repeats = repeated_strategy_observations(previous, "termination", errors, history)
        if repeats:
            lines.append(
                "The current/previous termination response repeats a tactic signature under "
                "the same diagnostic fingerprint. This is an observation, not an automatic "
                "rejection; make any next proposal materially different where appropriate."
            )
        if recent[-1].get("progress_status") == "no_progress":
            lines.append(
                "The previous termination candidate left the same compiler diagnostics. "
                "Do not repeat the same measure argument or same tactic sequence unchanged. "
                "Inspect each actual recursive-call obligation separately."
            )
        elif recent[-1].get("progress_status") == "regressed":
            lines.append(
                "The previous termination candidate increased compiler diagnostics. "
                "Avoid extending that failed structure."
            )
    return base.rstrip() + "\n" + "\n".join(lines) + "\n"


def choose_correctness_repair(attempt: int, max_calls: int, previous: str,
                              definition: str, theorem: str, errors: Sequence[str],
                              attempted_sites: set[tuple], *,
                              last_action: str = "", progress: dict | None = None,
                              history: Sequence[dict[str, Any]] = ()):
    """Adapt scope after a compiler-measured no-progress/regression event.

    The final budget slot remains a whole-proof attempt as in Stage 3.3.9.
    """
    if attempt == 1 or attempt >= max_calls or not previous or not errors:
        return _base_choose(
            attempt, max_calls, previous, definition, theorem, errors,
            attempted_sites, last_action=last_action, progress=progress,
        )
    last = next((item for item in reversed(history)
                 if item.get("phase") == "correctness"), None)
    if last:
        status = last.get("progress_status")
        action = last.get("action", "")
        if status in {"no_progress", "regressed"} and action in {
            "branch", "tactic_line", "tactic", "local", "local_body",
        }:
            return (
                "whole", None,
                f"Adaptive escalation: prior localized repair had {status}; "
                "request a fresh whole proof using the current compiler state."
            )
        if status in {"no_progress", "regressed"} and action in {
            "whole", "whole_proof",
        }:
            site = select_site(previous, definition, theorem, errors, prefer_branch=True)
            if site is not None:
                key = (
                    site.kind, site.start, site.stop, sha(site.original),
                    diagnostic_fingerprint(errors),
                )
                if key not in attempted_sites:
                    return (
                        site.kind, site,
                        f"Adaptive scope change: prior whole-proof attempt had {status}; "
                        "try a bounded repair at a distinct compiler-positioned region."
                    )
    return _base_choose(
        attempt, max_calls, previous, definition, theorem, errors,
        attempted_sites, last_action=last_action, progress=progress,
    )


def event_progress_metrics(events: Sequence[dict[str, Any]]) -> dict[str, int]:
    """Derive progress counters from persisted controller events, not scattered increments."""
    counts = Counter()
    repair_phases = {"correctness", "termination"}
    for event in events:
        progress = event.get("progress_status")
        if not progress:
            continue
        counts["lean_checked_repair_events"] += 1
        counts[f"progress_{progress}"] += 1
        if event.get("phase") in repair_phases and progress == "no_progress":
            counts["nonprogress_repair_events"] += 1
        if event.get("phase") in repair_phases and progress == "regressed":
            counts["regressed_repair_events"] += 1
        if event.get("phase") in repair_phases and progress in {
            "diagnostics_reduced", "mixed_change_with_reduction",
        }:
            counts["progressing_repair_events"] += 1
    return dict(counts)


def enrich_goal_record(record: dict[str, Any], definition: str) -> dict[str, Any]:
    """Attach transparent syntax classifications to an actual Lean trace_state record."""
    goal = str(record.get("pre_tactic_goal") or "")
    hypotheses = record.get("pre_tactic_hypotheses") or []
    result = dict(record)
    result["goal_shape"] = classify_goal_shape(goal, definition)
    result["induction_alignment_facts"] = induction_alignment_audit(hypotheses, definition)
    result["evidence_only"] = True
    result["not_a_proof_verdict"] = True
    return result
