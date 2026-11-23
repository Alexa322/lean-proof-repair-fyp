"""Stage 3.3.12: evidence-aware continuation over the unmodified 3.3.11 controller.

Only Opus authors candidate proof terms. These functions classify *observations*,
never establish Lean propositions or synthesize replacement proofs.
"""
from __future__ import annotations

import hashlib
import re
from typing import Any, Sequence

import stage3311_controller as previous_stage
from stage3311_diagnostics import analyze_termination_context

_VERSION = "3.3.12"

# Keep the 3.3.11 APIs and semantics unless specifically strengthened here.
extract_termination_measure = previous_stage.extract_termination_measure
measure_fingerprint = previous_stage.measure_fingerprint
normalize_measure = previous_stage.normalize_measure
choose_correctness_repair = previous_stage.choose_correctness_repair
assess_progress = previous_stage.assess_progress
event_progress_metrics = previous_stage.event_progress_metrics
enrich_goal_record = previous_stage.enrich_goal_record
repair_diagnostics = previous_stage.repair_diagnostics
is_repeated_strategy = previous_stage.is_repeated_strategy
termination_measure_metrics = previous_stage.termination_measure_metrics
repeated_strategy_observations = previous_stage.repeated_strategy_observations

_IDENTIFIER = r"[A-Za-z_][A-Za-z0-9_']*"
_PARAM = re.compile(r"\(\s*([A-Za-z_][A-Za-z0-9_']*)\s*:\s*([^()]+)\)")
_CLAIM = re.compile(r"\bhave\s+(?:" + _IDENTIFIER + r"\s*)?:\s*(.+?)\s*:=\s*by\b", re.S)


def _declared_parameter_type(definition: str, root: str) -> str | None:
    for match in _PARAM.finditer(definition or ""):
        if match.group(1) == root:
            return match.group(2).strip()
    return None


def measure_parameter_evidence(definition: str, measure: str | None) -> dict[str, Any]:
    """Resolve ONLY a directly-declared name or a recognized accessor's root.

    Recognizing a root does not establish that its accessor is a valid measure.
    """
    measure = normalize_measure(measure)
    root = None
    accessor = None
    if measure and re.fullmatch(_IDENTIFIER, measure):
        root = measure
    elif measure:
        match = re.fullmatch(rf"({_IDENTIFIER})\.(natAbs|length)", measure)
        if match:
            root, accessor = match.groups()
    typ = _declared_parameter_type(definition, root) if root else None
    return {"measure": measure, "parameter": root if typ else None,
            "parameter_type": typ, "accessor": accessor,
            "resolved": bool(typ), "evidence_only": True}


def latest_measure_from_history(history: Sequence[dict[str, Any]]) -> dict[str, Any] | None:
    for item in reversed(history):
        if item.get("phase") == "termination" and item.get("termination_measure"):
            return {"measure": item["termination_measure"], "attempt": item.get("attempt"),
                    "lean_checked": bool(item.get("lean_checked")),
                    "lean_verdict": item.get("lean_verdict"),
                    "rejected_before_lean": not bool(item.get("lean_checked"))}
    return None


def measure_reconsideration_evidence(definition: str, proof: str,
                                     errors: Sequence[str],
                                     history: Sequence[dict[str, Any]] = ()) -> dict[str, Any]:
    """Gate only with compiler evidence for a *checked* failed proposal.

    A pre-Lean rejected response is visible for feedback, but never treated as
    a Lean failure or used to infer a decrease obligation.
    """
    measure = extract_termination_measure(proof)
    checked = bool(proof and measure and not history)
    if history:
        last = next((item for item in reversed(history)
                     if item.get("phase") == "termination" and item.get("lean_checked")), None)
        if last and last.get("lean_verdict") == "failed":
            if not measure:
                measure = last.get("termination_measure")
            checked = measure == last.get("termination_measure")
        else:
            checked = False
    evidence = measure_parameter_evidence(definition, measure)
    text = "\n".join(str(e) for e in errors)
    # Require an actual sizeOf decrease obligation, not a generic failure or
    # the fact that a measure happens to have a scalar root.
    size_of_goal = (len(re.findall(r"\bsizeOf\b", text)) >= 2
                    and bool(re.search(r"omega could not prove|unsolved goals|termination", text, re.I)))
    scalar = evidence["parameter_type"] in {"Int", "ℤ", "Rat", "Real", "Float"}
    recognized = evidence["accessor"] in (None, "natAbs")
    triggered = bool(checked and size_of_goal and scalar and recognized)
    return {"triggered": triggered, "measure": measure,
            "measure_type": evidence["parameter_type"],
            "parameter": evidence["parameter"], "accessor": evidence["accessor"],
            "lean_checked_failed_measure": bool(checked),
            "compiler_sizeof_obligation": bool(size_of_goal),
            "evidence": ("Compiler reports a sizeOf decrease obligation for the named scalar parameter; "
                         "Opus may independently reconsider the measure." if triggered else ""),
            "evidence_only": True, "not_a_proof_verdict": True}


def should_localize_termination(attempt: int, max_calls: int,
                                definition: str, previous: str,
                                errors: Sequence[str],
                                history: Sequence[dict[str, Any]] = ()) -> bool:
    if attempt != 2 or attempt >= max_calls or not previous or not errors:
        return False
    if not extract_termination_measure(previous):
        return False
    return not measure_reconsideration_evidence(definition, previous, errors, history)["triggered"]


def _unfence(text: str) -> str:
    text = (text or "").strip()
    m = re.search(r"```(?:lean|lean4)?\s*(.*?)```", text, re.S | re.I)
    return m.group(1).strip() if m else text


def _canonical_proof(text: str) -> str:
    """Compare essentially identical code without confusing different proof terms.

    Only whitespace/comments and declared local *have* binder names are erased;
    expressions, tactic arguments, and order must remain unchanged.
    """
    text = _unfence(text)
    text = "\n".join(line.split("--", 1)[0].strip() for line in text.splitlines())
    names = []
    for m in re.finditer(r"\bhave\s+(" + _IDENTIFIER + r")\s*:", text):
        name = m.group(1)
        if name not in names:
            names.append(name)
    for i, name in enumerate(names):
        text = re.sub(r"(?<![A-Za-z0-9_'])" + re.escape(name) + r"(?![A-Za-z0-9_'])", f"_H{i}_", text)
    return re.sub(r"\s+", " ", text).strip()


def _claim_normalization(text: str) -> str:
    return re.sub(r"\s+", "", text).replace("ℤ", "Int")


def relation_claims(text: str) -> list[str]:
    """Record explicit `have : ... := by` assertions, not inferred hypotheses."""
    text = _unfence(text)
    result = []
    for match in _CLAIM.finditer(text):
        assertion = match.group(1).strip()
        # Strip trailing tactics if a malformed response confused the regexp.
        if "\n" in assertion:
            assertion = assertion.split("\n", 1)[0]
        if "=" not in assertion or len(assertion) > 350:
            continue
        value = _claim_normalization(assertion)
        if value not in result:
            result.append(value)
    return result


def tactic_sequence(text: str) -> tuple[str, ...]:
    """Tactic verbs as *advisory* evidence across local and whole scopes."""
    result=[]
    for line in _unfence(text).splitlines():
        line=line.strip()
        line=re.sub(r"^[·|]\s*", "", line)
        if line.startswith(("termination_by", "decreasing_by", "by", "case ")):
            continue
        # Inspect nested tactics and 'have' declarations without inventing steps.
        m=re.match(r"(all_goals|have|simp_wf|simp|omega|rfl|rw|exact|apply|constructor|cases|split|ring|linarith|aesop|norm_num|assumption|intro|induction)\b", line)
        if m: result.append(m.group(1))
    return tuple(result)


def record_response(raw_output: str, candidate: str | None, *,
                    attempt: int, phase: str, action: str,
                    errors_before: Sequence[str], rejection: str = "",
                    measure_source: str | None = None) -> dict[str, Any]:
    row = previous_stage.record_response(
        raw_output, candidate, attempt=attempt, phase=phase, action=action,
        errors_before=errors_before, rejection=rejection,
        measure_source=measure_source,
    )
    row["stage_version"] = _VERSION
    raw = _unfence(raw_output)
    row["raw_proof_canonical_sha256"] = hashlib.sha256(_canonical_proof(raw).encode()).hexdigest()
    row["raw_tactic_sequence"] = list(tactic_sequence(raw))
    row["raw_relation_claims"] = relation_claims(raw)
    if candidate is not None:
        row["candidate_canonical_sha256"] = hashlib.sha256(_canonical_proof(candidate).encode()).hexdigest()
    return row


def strategy_record(proof: str, *, attempt: int, phase: str, action: str,
                    verdict: str, errors: Sequence[str],
                    errors_before: Sequence[str] = ()) -> dict[str, Any]:
    row = previous_stage.strategy_record(proof, attempt=attempt, phase=phase,
        action=action, verdict=verdict, errors=errors, errors_before=errors_before)
    row["stage_version"] = _VERSION
    row["canonical_lean_sha256"] = hashlib.sha256(_canonical_proof(proof).encode()).hexdigest()
    row["relation_claims"] = relation_claims(proof)
    return row


def repeated_failed_proof(candidate: str, history: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    if not candidate: return []
    sha = hashlib.sha256(_canonical_proof(candidate).encode()).hexdigest()
    return [{"attempt": row.get("attempt"), "action": row.get("action"),
             "kind": "canonical_whole_proof_replay"}
            for row in history if row.get("lean_checked") is True
            and row.get("lean_verdict") == "failed"
            and row.get("candidate_canonical_sha256") == sha]


def cross_scope_observations(raw_output: str, phase: str,
                             history: Sequence[dict[str, Any]],
                             action: str | None = None) -> list[dict[str, Any]]:
    candidate_seq = tactic_sequence(raw_output)
    candidate_claims = set(relation_claims(raw_output))
    observations=[]
    for row in history:
        if row.get("lean_checked") is not True or row.get("lean_verdict") != "failed":
            continue
        if row.get("phase") != phase:
            continue
        old_seq = tuple(row.get("raw_tactic_sequence") or ())
        overlap = set(candidate_claims) & set(row.get("raw_relation_claims") or ())
        similar = bool(len(candidate_seq)>=3 and len(old_seq)>=3
                       and candidate_seq==old_seq)
        # The claim match is stronger evidence than a shared simp/omega signature.
        if overlap or similar:
            observations.append({"attempt": row.get("attempt"), "action": row.get("action"),
                "current_scope_differs": bool(action and row.get("action") != action),
                "repeated_relation_claims": sorted(overlap),
                "same_tactic_sequence": similar,
                "lean_checked_failure": True, "evidence_only": True})
    return observations


def unsupported_claim_replays(raw_output: str, phase: str,
                              history: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    """Highlight repeated *failed assertions*; do not assert they're false."""
    candidate_claims = set(relation_claims(raw_output))
    observations=[]
    for row in history:
        if row.get("phase") != phase or not row.get("lean_checked") or row.get("lean_verdict") != "failed":
            continue
        overlap = candidate_claims & set(row.get("raw_relation_claims") or ())
        if phase == 'termination' and 'unverified_pattern_variable_relation' not in (row.get('context_issue_kinds') or []):
            continue
        if overlap:
            observations.append({"prior_attempt": row.get("attempt"),
                "repeated_claims": sorted(overlap), "evidence_only": True})
    return observations


def termination_feedback(definition: str, errors: Sequence[str], previous: str = "",
                         history: Sequence[dict[str, Any]] = ()) -> str:
    base = previous_stage.termination_feedback(definition, errors, previous, history)
    latest = latest_measure_from_history(history)
    lines=["\nSTAGE 3.3.12 REJECTED-RESPONSE MEMORY (not compiler evidence):"]
    if not previous and latest:
        lines.append(f"- Last Opus response attempted measure `{latest['measure']}` "
                     f"(attempt {latest['attempt']}); "
                     + ("Lean checked it and reported failure." if latest["lean_checked"] else
                        "the response was rejected BEFORE Lean and the measure is NOT Lean-tested."))
    elif not previous:
        lines.append("- No earlier explicit termination measure is recorded.")
    for item in [r for r in history if r.get("phase")=="termination" and not r.get("lean_checked")][-3:]:
        lines.append(f"- Attempt {item.get('attempt')} rejected before Lean: "
                     f"measure={item.get('termination_measure') or '(none)'}; "
                     f"reason={str(item.get('rejection_reason') or 'not recorded')[:250]}.")
    checked = [r for r in history if r.get('phase')=='termination' and r.get('lean_checked')]
    if checked:
        lines.append("Previously Lean-checked measures: " + ", ".join(
            f"`{r.get('termination_measure')}` (attempt {r.get('attempt')}, verdict {r.get('lean_verdict')})"
            for r in checked[-4:]))
    attempts_by_measure = {}
    for row in history:
        if row.get('phase')=='termination' and row.get('termination_measure'):
            key=row['termination_measure']
            attempts_by_measure[key]=attempts_by_measure.get(key,0)+1
    for measure, count in attempts_by_measure.items():
        if count >= 2:
            lines.append(f"- Measure `{measure}` has appeared in {count} responses without a Lean-verified "
                         "termination proof. This does not establish an invalid measure; "
                         "independently reassess the measure and the failed tactic strategy.")
    for row in checked[-2:]:
        claims=row.get('raw_relation_claims') or []
        if claims:
            lines.append("Lean previously failed a candidate containing these stated relations "
                         "(not necessarily because those relations are false): "
                         + ", ".join('`'+x+'`' for x in claims[:3]))
    lines.append("Do not treat unverified or unreported source/pattern variable relationships "
                 "as established hypotheses. Any new claim must be justified in the actual Lean context.")
    return base.replace("STAGE 3.3.11", "STAGE 3.3.12") + "\n".join(lines) + "\n"


def append_repair_strategy_feedback(prompt: str, definition: str,
                                    previous_proof: str, errors: Sequence[str],
                                    history: Sequence[dict[str, Any]] = (),
                                    *, phase: str = "correctness") -> str:
    base=previous_stage.append_repair_strategy_feedback(prompt, definition,
            previous_proof, errors, history, phase=phase)
    latest=[r for r in history if r.get('phase')=='correctness' and r.get('lean_checked') is True
            and r.get('lean_verdict')=='failed'][-3:]
    if latest:
        base += "\nSTAGE 3.3.12 CROSS-SCOPE CHECK: previously failed whole/local attempts may " \
                "share tactics. Do not repeat an unchanged failed body or unestablished " \
                "relation; a new Lean-justified argument is required.\n"
    return base.replace("STAGE 3.3.11", "STAGE 3.3.12")


def fold_goal_feedback(errors: Sequence[str], state_records: Sequence[dict[str, Any]] = ()) -> str:
    """Use ONLY actual Lean diagnostic goals or captured Lean pre-tactic states."""
    compiler_goals=[]
    for error in errors:
        compiler_goals.extend(re.findall(r"(?m)^\s*⊢\s*([^\n]+(?:\n\s+[^\n]+){0,3})", str(error)))
    pre_state_goals=[str(x.get('pre_tactic_goal') or '') for x in state_records]
    goals=compiler_goals+pre_state_goals
    folds=[g for g in goals if g.count('List.foldl')>=2 and '=' in g]
    if not folds:
        return ''
    return ("\nSTAGE 3.3.12 STRUCTURAL FOLD-GOAL EVIDENCE "
        "(from Lean diagnostics/pre-tactic states; NOT a proof):\n"
        "- Lean displays an equality containing two List.foldl computations. "
        "Before asking an arithmetic solver to prove equality of the results, "
        "inspect whether the fold functions, list arguments, and initial accumulators "
        "have been aligned in the current branch.\n"
        "- If an initial accumulator includes an if-expression, inspect the actual "
        "reported branch hypotheses before treating its value as simplified. "
        "A comparison hypothesis is not automatically a fold equality.\n"
        "- No lemma, tactic sequence, or completed proof is supplied here. "
        "Only a complete Lean check can verify the result.\n")
