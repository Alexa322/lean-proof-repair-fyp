"""Stage 3.3.16 indentation-safe branch-integrity compiler-guided repair benchmark: Opus-only + structured compiler feedback.

Usage: place beside promptAgent.py, proto.py, test.py and benchmark_five_cases/.
Run in PyCharm or: python run_original_five_stage3_3_16.py

This benchmark deliberately keeps the SAME five fixed Python functions and
strong correctness theorem headers as the original evaluations. It disables:
- generic tactic candidate search, functional-induction scaffolds, schemas
- engineered case-specific proof or termination hints
- saved proofs, cached proofs, and prior model responses
- theorem weakening, changing Python functions, and changing Lean definitions

Opus alone supplies any needed TERMINATION proof and each CORRECTNESS proof.
The actual Lean compiler independently checks every candidate and the final
combined check.lean. There is no guaranteed success rate.
"""
from __future__ import annotations

from contextlib import redirect_stdout
from contextlib import contextmanager
import argparse
import fcntl
from stage32_transport import (OpusJournal, TransientOpusFailure, PermanentOpusFailure,
    atomic_json, atomic_text, digest)
from stage32_goal_probe import probe_goal
from stage339_evidence import (severity_audit, summarize_severity, correctness_goal_probe,
    proof_path_attribution, contains_anonymous_name)
from datetime import datetime
from pathlib import Path
from uuid import uuid4

from lean_diagnostics_stage2_1 import analyze, for_opus, is_infrastructure_failure
from stage21_proof_utils import extract_single_proof, propose_repairs as propose_intro_repairs, propose_termination_repairs
from stage31_localized_repair import (select_site,
    select_termination_body, apply_termination_body, termination_local_prompt)
from stage339_integrity import apply_structural_fragment
from stage334_progress import (localized_prompt, analyze_branch_progress)
from stage334_cleanup import propose_redundant_clear_after_subst
from stage339_error_feedback import (
    compiler_issues, ordered_probe_issues, make_probe_records, probe_state_identity,
    format_prompt_evidence, MAX_DISTINCT_STATES, MAX_ISSUES_IN_PROMPT,
)
from stage339_have_probe import probe_have_line
from stage339_goal_feedback import classify_goal_shape, induction_alignment_audit
from stage31_controller import (feedback_changed,
    diagnostic_fingerprint, propose_redundant_suffix, sha)
from stage3316_controller import (
    append_repair_strategy_feedback, termination_feedback,
    choose_correctness_repair, repair_diagnostics, strategy_record,
    is_repeated_strategy, record_response, assess_progress,
    event_progress_metrics, enrich_goal_record, repeated_strategy_observations,
    should_localize_termination, termination_measure_metrics,
    measure_reconsideration_evidence,
    fold_goal_feedback, cross_scope_observations,
    unsupported_claim_replays, repeated_failed_proof,
    audit_explicit_relations, audit_termination_failure, recurring_goal_evidence,
)
from stage3311_diagnostics import analyze_termination_context
import ast
import csv
import hashlib
import io
import json
import os
import re
import shutil
import sys
import time
import traceback

# ----------------------- BENCHMARK SETTINGS -------------------------------
CASES = (
    "factorial",
    "reverse_acc",
    "maximum_acc",
    "stack_push_pop",
    "binary_search",
)
MAX_TERMINATION_OPUS_CALLS = 3       # per algorithm, only if Lean needs it
MAX_CORRECTNESS_OPUS_CALLS = 4       # per algorithm, 1 proposal + 3 repairs
MAX_TOTAL_OPUS_CALLS = 35           # across all five cases
MAX_LEAN_SECONDS = 160
SHOW_FULL_PROMPTS = True
SHOW_TRANSLATOR_AST = False          # full AST is ALWAYS saved in each case folder
SEMANTIC_MODE = "audit"              # "audit" = block definite mismatches; "strict" also blocks REVIEW
ENABLE_DIFFERENTIAL_TESTS = True      # test fixed, trusted benchmark functions on matching inputs
ENABLE_LOCAL_CLEANUP = True           # try tiny compiler-guided repair before next Opus request
# ------------------------------------------------------------------------

ROOT = Path(__file__).resolve().parent
FIXTURES = ROOT / "benchmark_five_cases"
RUN_BASE = ROOT / "runs" / "evaluations" / "opus_only_five_stage3_3_16"
PUBLISH_COMBINED_CHECK = False
STAGE3316_VERSION = "3.3.16"
ENABLE_TERMINATION_GOAL_PROBES = True
ENABLE_CORRECTNESS_GOAL_PROBES = True
ENABLE_SEVERITY_AUDIT = True
NO_LEAN_HOLES = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|partial)\b")


# Original fixture hashes from the prior five-algorithm evaluation. These lock
# comparability; they contain NO theorem proofs or proof hints.
FIXTURE_SHA256 = {
    "factorial": ("dd2969f6853155e8cfb2241f2d742972bd77156d4edeb34b33ea9b2c5ebb4c88",
                  "7147ca13369819c2b6c560a5ee625df344e4c8e2b743ff5a0d36a856111d2d01"),
    "reverse_acc": ("f78e5ea18796ab76435c593e7a3da24f67ea619d69867c61165a7ea64e98f199",
                    "c265ed7aeb7ed8494b0a3c474aa1aeddad2cec9ba8158c5b5cc84abc632ed7c3"),
    "maximum_acc": ("813477c7c5724893f008ddaf9c8eb20260cb2819108a6f681fb2f5a48c36e467",
                    "029ae39564a558bfb74bd64fb1a49f4aad16dba0d6cfba4e3b7ebe6f998ba129"),
    "stack_push_pop": ("dd309eece3008e437aa474b3f943b73330480fdf6064709998fd272e2e371d0f",
                       "b339e0eaeb8f3b87bb2e0360207a9be4f7db0170b36f225ef5d0e64da646cc15"),
    "binary_search": ("fbd644068998a2562f4baaf813aa4c6618257042cafc44900eaf44788fd60378",
                      "bee24452d2cb523836ba4b1503435c712c26c269a19dec6d081d3e3ca8e3df1a"),
}


def check_original_fixture_hashes():
    for case in CASES:
        for suffix, digest in zip((".py", "_theorem.txt"), FIXTURE_SHA256[case]):
            p = FIXTURES / (case + suffix)
            if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest() != digest:
                raise ValueError("Original fixture changed; not comparable: " + str(p))


class Tee:
    def __init__(self, *streams):
        self.streams = streams

    def write(self, value):
        for stream in self.streams:
            stream.write(value)
        return len(value)

    def flush(self):
        for stream in self.streams:
            stream.flush()


def heading(title):
    print("\n" + "=" * 84 + "\n" + title + "\n" + "=" * 84, flush=True)


def save(path: Path, value: str):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(value.rstrip() + "\n", encoding="utf-8")


def save_json(path: Path, obj):
    save(path, json.dumps(obj, indent=2, ensure_ascii=False))


def safe_case_header(theorem: str, pa, tp) -> str:
    normalized, discarded = pa.normalize_theorem_header(theorem)
    if discarded or normalized != theorem.strip():
        raise ValueError("The original theorem header must contain no proof or modifications")
    if tp._check_theorem_header(normalized) != normalized:
        raise ValueError("Theorem header did not pass the fixed-header check")
    return normalized


def lean_check(tp, definition: str, extra: str, case_folder: Path, label: str):
    """Use exactly the existing Lean/Mathlib checker; never reuse a prior result."""
    filename = f"opus_five_{uuid4().hex[:14]}.lean"
    content = "import Mathlib\n\n" + definition.strip() + (
        "\n\n" + extra.strip() if extra.strip() else ""
    ) + "\n"
    if NO_LEAN_HOLES.search(content):
        return False, ["Unsafe/unproved declaration detected; no Lean compilation performed"]
    save(case_folder / f"{label}.lean", content)
    try:
        passed, errors, *_ = tp.verify(filename, definition, extra,
                                        timeout=MAX_LEAN_SECONDS)
        structured = analyze(errors)
        save_json(case_folder / f"{label}_structured_diagnostics.json", structured)
        if ENABLE_SEVERITY_AUDIT and not passed and errors and any(
                re.search(r"deprecat|warning|unknown|error:.*tactic|simp_arith", e, re.I)
                for e in errors):
            try:
                audited = severity_audit(tp, definition, extra, case_folder, label)
                print('STAGE 3.3.16 LEAN SEVERITY EVIDENCE:', summarize_severity(audited))
            except Exception as evidence_exc:
                print('STAGE 3.3.16: optional severity probe unavailable:',
                      type(evidence_exc).__name__, str(evidence_exc)[:180])
        if errors:
            print("STAGE 3.3.16 DIAGNOSTICS:", json.dumps(structured["by_type"], sort_keys=True))
            for item in structured["issues"][:3]:
                if item["goal"]:
                    print("Lean-reported goal:", item["goal"])
        return bool(passed), list(errors)
    finally:
        (tp.LEAN_PROJECT / filename).unlink(missing_ok=True)


def compiler_unavailable(errors):
    return is_infrastructure_failure(errors)


def print_errors(errors):
    if errors:
        for line in errors:
            print("  " + line)
    else:
        print("  (no Lean errors)")


class OpusBudget(OpusJournal):
    """Stage 3.3.16 journal preserves original 35 logical proof-request budget."""
    def __init__(self, pa, run_folder, *, max_retries=2, base_delay=2.0,
                 delay_cap=30.0, sleeper=time.sleep):
        super().__init__(pa, run_folder, max_calls=MAX_TOTAL_OPUS_CALLS,
            max_retries=max_retries, base_delay=base_delay,
            delay_cap=delay_cap, sleeper=sleeper,
            full_prompts=SHOW_FULL_PROMPTS)


SYS_TERMINATION = (
    "Output exactly ONE fenced lean block and NO prose or alternatives. "
    "You are an expert in Lean 4 and Mathlib. You must independently write "
    "a sound termination proof for an immutable translated Lean definition. "
    "Return only a Lean termination_by / decreasing_by block. The compiler "
    "will verify it and its diagnostics will be returned if it fails."
)
SYS_CORRECTNESS = (
    "Output exactly ONE fenced lean block and NO prose or alternatives. "
    "You are an expert in Lean 4 and Mathlib. Independently prove the supplied "
    "fixed theorem for the already verified Lean definition. Return ONLY the "
    "complete tactic proof starting with by. You will get the real Lean "
    "compiler errors if your proposal fails."
)


SYS_CORRECTNESS_LOCAL = (
    "Output exactly ONE fenced lean fragment and NO prose or alternatives. "
    "You are an expert Lean 4 proof engineer. Return ONLY the replacement "
    "Lean tactic or branch fragment for the specified failing source region. "
    "Do not regenerate a complete proof; the caller preserves all other lines "
    "and independently checks the patched theorem with Lean."
)
SYS_TERMINATION_LOCAL = (
    "Output exactly ONE fenced lean fragment and NO prose or alternatives. "
    "You are an expert Lean 4 termination proof engineer. Return ONLY replacement "
    "decreasing_by tactics. The function and measure are immutable for this "
    "repair, and Lean will recheck the entire definition."
)


def termination_prompt(function: str, errors: list[str], previous: str,
                       previous_rejection: str, extra_goal_trace: str = '') -> str:
    return f"""Propose a NEW complete Lean 4 termination proof for the function below.

You must devise the proof yourself. No theorem-specific hints, prepared
termination proofs, templates or cached proofs are provided.
Return ONLY one complete block beginning with `termination_by` and containing
`decreasing_by`. Use Lean 4.31 syntax: since Lean 4.6, `termination_by` takes
its measure expression directly; do not prefix the measure with the function
name or bind named parameters using `=>`. Return ONE proposal, not alternatives.
A Lean hypothesis expressed using `decide` is a Boolean proposition; inspect
whether the branch constraints need simplification before arithmetic reasoning.
Lean-generated names containing the symbol ✝ (such as h✝) are display-only;
never reference them verbatim in tactics. If needed, rename or expose such
hypotheses with valid Lean tactics. Distinguish unknown/deprecated tactics from
mathematical failures. Do not assume warnings prove or disprove termination.
Do not rewrite the definition, change recursive calls, use
sorry/admit/axiom/unsafe/partial, or add imports/declarations.

FIXED TRANSLATED FUNCTION:
{function}

PREVIOUS OPUS PROOF (if any):
{previous or '(none)'}

PREVIOUS REJECTION (if any):
{previous_rejection or '(none)'}

TARGETED LEAN DIAGNOSTICS:
{for_opus(errors)}

{('SUPPLEMENTAL LEAN trace_state PROBE (diagnostic only, not a proof or newly invented goal):' + chr(10) + extra_goal_trace) if extra_goal_trace else ''}
"""


def correctness_prompt(function: str, theorem: str, errors: list[str],
                       previous: str, previous_rejection: str) -> str:
    return f"""Write a NEW and COMPLETE Lean 4 proof of the FIXED theorem below.

You must construct the proof yourself. There are no supplied generic proof
candidates, functional-induction scaffolds, engineered hints, schemas, or
previously successful proofs. You can independently choose any legitimate
Lean / Mathlib tactics or lemmas. The function and theorem are IMMUTABLE.
Return ONLY the Lean proof starting with `by`, not the theorem header.
Return exactly ONE proof, not multiple options. The theorem binders already
exist in the goal context; use `intro` only when the goal actually has binders.
When repairing, preserve previously correct steps where feasible, changing the
smallest failing portion. Do not use sorry/admit/axiom/unsafe/partial, add declarations, or weaken the
statement. An independent Lean compiler check determines whether it worked.

VERIFIED TRANSLATED FUNCTION (including termination if necessary):
{function}

ORIGINAL FIXED CORRECTNESS THEOREM:
{theorem}

PREVIOUS OPUS PROOF (if any):
{previous or '(none)'}

PREVIOUS REJECTION (if any):
{previous_rejection or '(none)'}

TARGETED LEAN DIAGNOSTICS:
{for_opus(errors)}
"""


def _correctness_probe_line(errors: list[str], preferred_message: str | None = None) -> int | None:
    """Select only a real, positioned Lean error line for a diagnostic probe."""
    issues = analyze(errors)["issues"]
    if preferred_message:
        exact = next((item for item in issues
                      if item.get("message") == preferred_message and item.get("line") is not None), None)
        if exact is not None:
            return exact["line"]
    # Prefer actionable proof errors over redundant-tactic notices, which may
    # occur after a previous tactic already closed the goal.
    for item in issues:
        if item.get("line") is not None and item.get("kind") != "redundant_tactic":
            return item["line"]
    return next((item["line"] for item in issues if item.get("line") is not None), None)


def _attach_correctness_goal_evidence(prompt: str, tp, definition: str, theorem: str,
                                      proof: str, errors: list[str], case_dir: Path,
                                      label: str, report: dict, *,
                                      preferred_message: str | None = None,
                                      localized: bool = False) -> str:
    """Attach bounded, error-aligned evidence for distinct Lean goal states.

    A printed case label is not a unique goal identity. Every complete goal
    parsed from each actual probe is considered separately; exact duplicate
    context+goal states are removed. Compiler issues remain intact regardless
    of whether a probe succeeds.
    """
    if not proof or not errors:
        return prompt
    issues = compiler_issues(errors)
    if not issues:
        return prompt

    records = []
    attempts = []
    seen_state_ids = set()
    for issue_index, issue in ordered_probe_issues(issues, preferred_message):
        if len(records) >= MAX_DISTINCT_STATES:
            break
        line = issue['line']
        issue_label = f"{label}_error_{issue_index+1:02d}"
        report['error_aligned_probe_attempts'] += 1
        raw_state = None
        try:
            raw_state = correctness_goal_probe(
                tp, definition, theorem, proof, line, case_dir, issue_label
            )
            if not raw_state:
                raw_state = probe_have_line(
                    tp, definition, theorem, proof, line, case_dir, issue_label
                )
        except Exception as exc:
            print('STAGE 3.3.16: optional error-aligned Lean probe unavailable:',
                  type(exc).__name__, str(exc)[:180])

        if not raw_state:
            attempts.append({
                'issue_index': issue_index, 'line': line,
                'status': 'no_lean_state_obtained',
            })
            continue

        parsed_records = [
            enrich_goal_record(record, definition)
            for record in make_probe_records(issue_index, issue, raw_state, definition)
        ]
        if not parsed_records:
            attempts.append({
                'issue_index': issue_index, 'line': line,
                'status': 'unparseable_lean_state',
            })
            continue

        selected_ids = []
        duplicate_ids = []
        parsed_case_labels = []
        for record in parsed_records:
            identity = probe_state_identity(record)
            record['state_identity'] = identity
            if record.get('probe_case'):
                parsed_case_labels.append(record['probe_case'])
            if identity in seen_state_ids:
                duplicate_ids.append(identity)
                continue
            if len(records) >= MAX_DISTINCT_STATES:
                break
            seen_state_ids.add(identity)
            records.append(record)
            selected_ids.append(identity)

        if selected_ids:
            status = 'selected_pre_tactic_states'
        elif duplicate_ids:
            status = 'duplicate_goal_states'
        else:
            status = 'state_limit_reached'
        attempts.append({
            'issue_index': issue_index,
            'line': line,
            'status': status,
            'lean_states_parsed': len(parsed_records),
            'selected_state_fingerprints': selected_ids,
            'duplicate_state_fingerprints': duplicate_ids,
            'case_labels': parsed_case_labels,
            'state_limit_omitted_count': max(
                0, len(parsed_records) - len(selected_ids) - len(duplicate_ids)
            ),
        })

    # Count only unique Lean states actually included in this prompt. The
    # classifier consumes printed trace_state evidence, not a guessed goal.
    report['fold_goal_classifications'] += sum(
        record.get('goal_shape') == 'list_fold_equality' for record in records
    )
    report['induction_alignment_warnings'] += sum(
        len(record.get('induction_alignment_facts') or []) for record in records
    )
    for record in records:
        shape = record.get('goal_shape') or 'other'
        shape_counts = report.setdefault('goal_shape_classification_counts', {})
        shape_counts[shape] = shape_counts.get(shape, 0) + 1

    cases_seen = {record['probe_case'] for record in records if record.get('probe_case')}
    case_counts = {}
    for record in records:
        case = record.get('probe_case')
        if case:
            case_counts[case] = case_counts.get(case, 0) + 1
    same_case_multi_goal = any(count > 1 for count in case_counts.values())
    state_fingerprints = [
        record.get('state_fingerprint') or record['state_identity']
        for record in records
    ]
    payload = {
        'stage_version': STAGE3316_VERSION,
        'source_proof_sha256': digest(proof),
        'evidence_only': True,
        'issue_count': len(issues),
        'issues': issues,
        'probe_attempts': attempts,
        'pre_tactic_states': records,
        'distinct_probed_cases': sorted(cases_seen),
        'distinct_probed_states': state_fingerprints,
        'distinct_state_count': len(records),
        'same_case_multi_goal': same_case_multi_goal,
        'state_identity_rule': 'sha256(normalized case + printed hypotheses + printed goal)',
        'state_timing_warning': (
            'trace_state is BEFORE the selected tactic; compiler goals may be AFTER tactics and differ'
        ),
        'not_a_proof_verdict': True,
    }
    save_json(case_dir / f"{label}_state_feedback.json", payload)
    if not records:
        return prompt

    for key in ('goal_state_feedback_prompts', 'error_aligned_feedback_prompts'):
        report[key] += 1
    report['goal_state_feedback_facts'] += sum(len(item['facts']) for item in records)
    report['error_aligned_probe_states'] += len(records)
    report['max_distinct_cases_per_prompt'] = max(
        report['max_distinct_cases_per_prompt'], len(cases_seen)
    )
    report['max_distinct_states_per_prompt'] = max(
        report.get('max_distinct_states_per_prompt', 0), len(records)
    )
    if len(cases_seen) > 1:
        report['multi_branch_feedback_prompts'] += 1
    if len(records) > 1:
        report['multi_goal_feedback_prompts'] += 1
    if same_case_multi_goal:
        report['same_case_multi_goal_feedback_prompts'] += 1

    if localized:
        report['localized_goal_state_probes'] += len(records)
    else:
        report['whole_proof_goal_state_probes'] += len(records)

    print('STAGE 3.3.16: error-aligned proof states added to',
          'localized' if localized else 'whole-proof', 'Opus prompt:',
          [(r['error_kind'], r['error_line'], r['probe_case'],
            (r.get('pre_tactic_goal') or '')[:90]) for r in records])
    return prompt.rstrip() + '\n\n' + format_prompt_evidence(issues, records) + '\n'


def diagnostic_severity_note(case_dir: Path, label: str) -> str:
    evidence_path = case_dir / (label + '_severity_evidence.json')
    if not evidence_path.is_file():
        return ''
    try:
        audit = json.loads(evidence_path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return ''
    return '\n\nSUPPLEMENTAL LEAN --json SEVERITY EVIDENCE (not a proof):\n' + summarize_severity(audit) + '\n'


def _append_stage3316_fold_context(prompt: str, errors: list[str],
                                  case_dir: Path, label: str, report: dict) -> str:
    """Append evidence-driven feedback; never generate tactics or theorem claims."""
    data_path = case_dir / f"{label}_state_feedback.json"
    states = []
    if data_path.exists():
        try:
            states = json.loads(data_path.read_text(encoding="utf-8")).get("pre_tactic_states", [])
        except (OSError, ValueError, TypeError):
            states = []
    feedback = fold_goal_feedback(errors, states)
    if feedback:
        report['fold_structural_feedback_events'] += 1
        return prompt.rstrip() + "\n" + feedback
    return prompt


def reject_termination(text: str, tp, previous: str):
    proof, issue = extract_single_proof(text, kind="termination")
    if proof is None:
        return None, issue
    accepted, reason = tp.proof_is_safe(proof, previous, set())
    if not accepted:
        return None, reason
    if re.search(r"(?m)^\s*(?:namespace|section|end|set_option|attribute|#)", proof):
        return None, "Extra Lean commands are not permitted in termination proof"
    return proof, ""


def reject_correctness(text: str, tp, previous: str):
    proof, issue = extract_single_proof(text, kind="correctness")
    if proof is None:
        return None, issue
    accepted, reason = tp.correctness_proof_is_safe(proof, previous, set())
    return (proof, "") if accepted else (None, reason)


def controller_event(report: dict, folder: Path, *, phase: str, action: str,
                     verdict: str, before: str = '', after: str = '',
                     errors_before=(), errors_after=(), details: str = ''):
    """Persist a controller decision plus compiler-derived progress accounting."""
    event = {
        'phase': phase, 'action': action, 'verdict': verdict,
        'before_sha16': sha(before), 'after_sha16': sha(after),
        'diagnostics_before': [x[0] for x in diagnostic_fingerprint(errors_before)],
        'diagnostics_after': [x[0] for x in diagnostic_fingerprint(errors_after)],
        'details': details,
    }
    if verdict in {'verified', 'lean_failed', 'new_feedback', 'no_progress'}:
        progress = assess_progress(
            errors_before, errors_after, lean_success=(verdict == 'verified')
        )
        event['progress_status'] = progress['status']
        event['progress'] = progress
    report['controller_events'].append(event)
    progress_metrics = event_progress_metrics(report['controller_events'])
    report['adaptive_progress_metrics'] = progress_metrics
    report['nonprogress_repairs'] = progress_metrics.get('nonprogress_repair_events', 0)
    report['regressed_repair_events'] = progress_metrics.get('regressed_repair_events', 0)
    report['progressing_repair_events'] = progress_metrics.get('progressing_repair_events', 0)
    save_json(folder / 'controller_events.json', report['controller_events'])
    print('STAGE 3.3.16 CONTROLLER:', json.dumps(event, ensure_ascii=False))


def settle_correctness_candidate(tp, function: str, theorem: str, proof: str,
                                 errors: list[str], folder: Path, attempt: int,
                                 report: dict, *, max_rounds: int = 4):
    """Recheck bounded deterministic edits; promote the latest changed feedback.

    If an edit exposes new errors, its checked proof+diagnostics become the
    next repair state. If it repeats the same error, stop retrying that edit.
    Every candidate receives a real Lean check; safety is revalidated.
    """
    current, current_errors = proof, list(errors)
    visited = {(sha(current), diagnostic_fingerprint(current_errors))}
    for round_no in range(1, max_rounds + 1):
        if not current_errors or compiler_unavailable(current_errors):
            break
        clear_cleanup = propose_redundant_clear_after_subst(
            current, function, theorem, current_errors)
        if clear_cleanup is not None:
            revised, description = clear_cleanup
            repairs = [(description, revised, 'redundant_clear_after_subst')]
        else:
            deletion = propose_redundant_suffix(current, function, theorem, current_errors)
            if deletion is not None:
                repairs = [(deletion.reason, deletion.candidate, 'suffix_deletion')]
            else:
                from local_proof_repair import propose_repairs as propose_trailing_repairs
                repairs = [(r.description, r.candidate, 'stage21_cleanup') for r in
                           propose_intro_repairs(current, current_errors) +
                           propose_trailing_repairs(current, current_errors)]
        if not repairs:
            break
        moved = False
        for description, revised, kind in repairs:
            if revised.strip() == current.strip() or sha(revised) == sha(current):
                continue
            report['local_cleanup_attempts'] += 1
            if kind == 'suffix_deletion':
                report['suffix_deletion_attempts'] += 1
            if kind == 'redundant_clear_after_subst':
                report['redundant_clear_after_subst_attempts'] += 1
            accepted, why_not = tp.correctness_proof_is_safe(revised, '', set())
            if not accepted:
                controller_event(report, folder, phase='correctness',
                    action=kind, verdict='rejected_safety', before=current,
                    after=revised, errors_before=current_errors,
                    details=why_not)
                continue
            label = f'controller_cleanup_{attempt:02d}_{round_no:02d}'
            save(folder / (label + '_candidate.txt'), revised)
            success, new_errors = lean_check(tp, function, theorem + ' := ' + revised,
                                            folder, label)
            save_json(folder / (label + '_verdict.json'),
                      {'verified': success, 'errors': new_errors, 'description': description})
            verdict = 'verified' if success else (
                'new_feedback' if feedback_changed(current_errors, new_errors)
                else 'no_progress')
            controller_event(report, folder, phase='correctness', action=kind,
                verdict=verdict, before=current, after=revised,
                errors_before=current_errors, errors_after=new_errors,
                details=description)
            if compiler_unavailable(new_errors):
                return revised, new_errors, False, kind
            if success:
                report['local_cleanup_successes'] += 1
                if kind == 'suffix_deletion':
                    report['suffix_deletion_successes'] += 1
                if kind == 'redundant_clear_after_subst':
                    report['redundant_clear_after_subst_successes'] += 1
                return revised, [], True, kind
            if not feedback_changed(current_errors, new_errors):
                # The controller_event above already counted this no-progress check.
                continue
            next_key = (sha(revised), diagnostic_fingerprint(new_errors))
            if next_key in visited:
                report['repeated_state_cycles'] = report.get('repeated_state_cycles', 0) + 1
                continue
            visited.add(next_key)
            current = revised
            current_errors = list(new_errors)
            report['error_state_promotions'] += 1
            moved = True
            break
        if not moved:
            break
    return current, current_errors, False, ''


def run_case(case: str, pa, tp, budget: OpusBudget, run_folder: Path) -> dict:
    case_dir = run_folder / "case_runs" / case
    case_dir.mkdir(parents=True, exist_ok=True)
    started = time.perf_counter()
    report = {
        "stage_version": STAGE3316_VERSION,
        "semantic_audit": None, "differential_result": None,
        "diagnostic_strategy": "resumable_stateful_repair_controller_stage3_3_16",
        "local_cleanup_attempts": 0, "local_cleanup_successes": 0,
        "localized_correctness_opus_calls": 0, "whole_correctness_opus_calls": 0,
        "localized_correctness_lean_successes": 0,
        "localized_correctness_final_verified": 0,
        "localized_termination_opus_calls": 0, "whole_termination_opus_calls": 0,
        "localized_termination_lean_successes": 0, "localized_patches_checked": 0,
        "termination_cleanup_attempts": 0, "termination_cleanup_successes": 0,
        "suffix_deletion_attempts": 0, "suffix_deletion_successes": 0,
        "error_state_promotions": 0, "nonprogress_repairs": 0,
        "branch_correctness_opus_calls": 0, "whole_fallback_opus_calls": 0,
        "structural_bullet_normalizations": 0,
        "branch_header_preservations": 0,
        "branch_header_patches_lean_checked": 0,
        "branch_header_final_verified": 0,
        "bullet_body_assemblies": 0,
        "bullet_body_patches_lean_checked": 0,
        "bullet_body_direct_lean_successes": 0,
        "bullet_body_final_verified": 0,
        "redundant_clear_after_subst_attempts": 0,
        "redundant_clear_after_subst_successes": 0,
        "structural_bullet_patches_lean_checked": 0,
        "structural_bullet_direct_lean_successes": 0,
        "structural_bullet_final_verified": 0,
        "branch_progress_events": [], "branch_error_clearance_events": 0,
        "final_progress_preserving_sibling_requests": 0,
        "final_progress_preserving_sibling_lean_checks": 0,
        "final_progress_preserving_sibling_verified": 0,
        "controller_events": [],
        "error_aligned_probe_attempts": 0,
        "error_aligned_probe_states": 0,
        "error_aligned_feedback_prompts": 0,
        "multi_branch_feedback_prompts": 0,
        "max_distinct_cases_per_prompt": 0,
        "max_distinct_states_per_prompt": 0,
        "multi_goal_feedback_prompts": 0,
        "same_case_multi_goal_feedback_prompts": 0,
        "goal_state_feedback_prompts": 0,
        "goal_state_feedback_facts": 0,
        "localized_goal_state_probes": 0,
        "whole_proof_goal_state_probes": 0,
        "duplicate_strategy_responses": 0,
        "induction_alignment_warnings": 0,
        "fold_goal_classifications": 0,
        "rewrite_failure_classifications": 0,
        "simp_timeout_classifications": 0,
        "termination_obligation_classifications": 0,
        "termination_measure_history_records": 0,
        "termination_distinct_measure_count": 0,
        "termination_repeated_measure_observations": 0,
        "termination_context_diagnostic_events": 0,
        "termination_context_diagnostic_counts": {},
        "termination_measure_reconsideration_gate_events": 0,
        "termination_rejected_measure_memory_events": 0,
        "termination_accessor_measure_recognitions": 0,
        "cross_scope_repetition_observations": 0,
        "unsupported_assumption_replays": 0,
        "canonical_replay_guards": 0,
        "fold_structural_feedback_events": 0,
        "explicit_relation_claims_observed": 0,
        "source_pattern_relation_cautions": 0,
        "termination_scope_warnings": 0,
        "termination_reflexive_equality_warnings": 0,
        "termination_division_warnings": 0,
        "termination_recurring_goal_observations": 0,
        "localized_termination_goal_probe_attempts": 0,
        "localized_termination_goal_probe_successes": 0,
        "repair_strategy_history_records": 0,
        "opus_response_history_records": 0,
        "lean_checked_strategy_records": 0,
        "strategy_repetition_observations": 0,
        "regressed_repair_events": 0,
        "progressing_repair_events": 0,
        "adaptive_progress_metrics": {},
        "goal_shape_classification_counts": {},
        "compiler_classification_events": 0,
        "repeated_state_cycles": 0,
        "case": case, "status": "not_verified", "verified": False,
        "translation_verified": False, "termination_verified": False,
        "theorem_verified": False, "termination_opus_calls": 0,
        "correctness_opus_calls": 0, "model_calls": 0,
        "generic_proof_attempts": 0, "engineered_proof_attempts": 0,
        "schema_attempts": 0, "cached_proof_attempts": 0,
        "proof_origin": None, "verified_file": None,
    }
    try:
        heading(f"CASE: {case} — ORIGINAL PYTHON FUNCTION")
        source_path = FIXTURES / f"{case}.py"
        theorem_path = FIXTURES / f"{case}_theorem.txt"
        source = source_path.read_text(encoding="utf-8").strip()
        theorem = safe_case_header(theorem_path.read_text(encoding="utf-8"), pa, tp)
        pa.validate_generated_python(source)
        if ast.parse(source).body[0].name != case:
            raise ValueError("Input function does not have the expected benchmark name")
        save(case_dir / "source_python.py", source)
        save(case_dir / "fixed_theorem.txt", theorem)
        print("Fixed Python source (NO regeneration):\n" + source)
        print("\nImmutable theorem statement:\n" + theorem)

        # Do not silently certify a translation that visibly changes source semantics.
        from semantic_guard import audit_python, enforce
        heading(f"{case} — SEMANTIC AST AUDIT")
        audit = audit_python(source)
        report["semantic_audit"] = audit
        save_json(case_dir / "semantic_audit.json", audit)
        print(json.dumps(audit, indent=2))
        if audit["status"] == "blocked" or (SEMANTIC_MODE == "strict" and audit["issues"]):
            report["status"] = "semantic_gate_rejected"
            print("STOP: semantic gate rejected the Python source.")
            return report

        heading(f"{case} — TRANSLATE PYTHON AST TO LEAN")
        from proto import translate
        ast_stdout = io.StringIO()
        with redirect_stdout(ast_stdout):
            raw = translate(source)
        save(case_dir / "full_ast_dump.txt", ast_stdout.getvalue())
        if SHOW_TRANSLATOR_AST:
            print(ast_stdout.getvalue())
        definition, existing_term = pa.split_translated_lean(raw)
        translated_source = definition + ("\n\n" + existing_term if existing_term else "")
        save(case_dir / "translated.lean", "import Mathlib\n\n" + translated_source)
        print("Original translator output:\n" + translated_source)
        print("Full AST printed to:", case_dir / "full_ast_dump.txt")

        heading(f"{case} — LEAN CHECK: TRANSLATED FUNCTION")
        ok, errors = lean_check(tp, definition, existing_term, case_dir,
                                "initial_function_check")
        print("Function/termination verified:", ok)
        print_errors(errors)
        save_json(case_dir / "initial_function_diagnostics.json",
                  {"verified": ok, "errors": errors})

        if compiler_unavailable(errors):
            print("STOP: Lean is unavailable or timed out; no paid Opus calls will be made.")
            report["status"] = "lean_unavailable"
            return report
        if not ok and existing_term:
            print("Translator supplied a termination block, but Lean rejected it.")
        previous = existing_term
        previous_issue = ""
        if not ok and pa.initial_lean_has_nontermination_errors(errors):
            print("The compiler reported a likely nontermination-independent translation error.")
            print("An Opus termination proof cannot fix a Lean definition/type error.")
            report["status"] = "lean_translation_error"
            return report

        # Termination is a separate proof phase. Stage 3 can replace ONLY the
        # decreasing_by tactics (not the measure) on its second Opus call.
        # The third call falls back to a NEW complete termination proposal.
        last_term_compiled = False
        termination_history: list[dict] = []
        termination_response_history: list[dict] = []
        for attempt in range(1, MAX_TERMINATION_OPUS_CALLS + 1) if not ok else ():
            report["termination_opus_calls"] += 1
            local_term = (
                last_term_compiled
                and should_localize_termination(
                    attempt, MAX_TERMINATION_OPUS_CALLS, definition,
                    previous, errors, termination_response_history,
                )
                and select_termination_body(previous, errors) is not None
                and not compiler_unavailable(errors)
                and any(item['kind'] in {'termination', 'arithmetic_goal',
                    'unsolved_goals', 'rewrite_failed', 'tactic_failed',
                    'simp_no_progress', 'redundant_tactic', 'other',
                    'unknown_identifier', 'type_mismatch'}
                    for item in analyze(errors)['issues'])
            )
            term_audit = repair_diagnostics(definition, errors)
            save_json(case_dir / f"stage3316_termination_audit_{attempt:02d}.json", term_audit)
            context_audit = analyze_termination_context(definition, previous, errors)
            save_json(case_dir / f"stage3316_termination_context_{attempt:02d}.json", context_audit)
            measure_gate = measure_reconsideration_evidence(
                definition, previous, errors, termination_response_history)
            if measure_gate.get('accessor'):
                report["termination_accessor_measure_recognitions"] += 1
            if not previous and any(r.get('termination_measure') and not r.get('lean_checked')
                                    for r in termination_response_history):
                report["termination_rejected_measure_memory_events"] += 1
            save_json(case_dir / f"stage3316_measure_gate_{attempt:02d}.json", measure_gate)
            if attempt == 2 and measure_gate["triggered"]:
                report["termination_measure_reconsideration_gate_events"] += 1
            report["termination_context_diagnostic_events"] += context_audit["issue_count"]
            for context_issue in context_audit["issues"]:
                kind = context_issue["kind"]
                report["termination_context_diagnostic_counts"][kind] = (
                    report["termination_context_diagnostic_counts"].get(kind, 0) + 1
                )
            report['compiler_classification_events'] += len(term_audit['failure_classes'])
            report["termination_obligation_classifications"] += int(
                "termination_obligation" in term_audit["failure_classes"])
            if local_term:
                report["localized_termination_opus_calls"] += 1
                old_term = previous
                save(case_dir / f"localized_termination_original_{attempt:02d}.txt", old_term)
                local_trace = None
                if ENABLE_TERMINATION_GOAL_PROBES and old_term and errors and not any(
                    item.get('goal') for item in analyze(errors)['issues']):
                    report['localized_termination_goal_probe_attempts'] += 1
                    try:
                        local_trace = probe_goal(tp, definition, old_term, case_dir,
                            f'termination_local_attempt_{attempt:02d}', timeout=MAX_LEAN_SECONDS)
                        if local_trace:
                            report['localized_termination_goal_probe_successes'] += 1
                            print('STAGE 3.3.16: Lean trace_state added to localized termination prompt')
                    except Exception as exc:
                        print('STAGE 3.3.16: Optional localized termination probe unavailable:',
                              type(exc).__name__, str(exc)[:160])
                if local_trace and termination_response_history and termination_response_history[-1].get('lean_checked'):
                    _prev_row = termination_response_history[-1]
                    _prev_audit = audit_termination_failure(old_term, errors, definition, local_trace)
                    _prev_audit['recurring_goals'] = recurring_goal_evidence(_prev_audit, termination_response_history[:-1])
                    report['termination_recurring_goal_observations'] += len(_prev_audit['recurring_goals'])
                    _prev_row['stage3316_failure_audit'] = _prev_audit
                    save_json(case_dir / 'termination_response_history.json', termination_response_history)
                    save_json(case_dir / f"stage3316_failure_audit_{attempt-1:02d}.json", _prev_audit)
                local_trace_note = (
                    '\nSUPPLEMENTAL LEAN trace_state PROBE (diagnostic only, not a proof):\n'
                    + local_trace + '\n' if local_trace else '')
                raw_proof = budget.ask(
                    case=case, phase="localized_termination", attempt=attempt,
                    system=SYS_TERMINATION_LOCAL,
                    prompt=(termination_local_prompt(definition, old_term, errors, previous_issue)
                            + termination_feedback(definition, errors, old_term, termination_response_history, local_trace or "")
                            + local_trace_note
                            + "\nDo not reference display-only anonymous hypothesis names containing ✝."
                              " Use Lean syntax to expose or simplify hypotheses instead.\n"),
                    case_folder=case_dir,
                )
                candidate, previous_issue = apply_termination_body(old_term, raw_proof)
                if candidate is not None:
                    accepted, why_not = tp.proof_is_safe(candidate, old_term, set())
                    if not accepted:
                        candidate, previous_issue = None, why_not
                    else:
                        # Frozen header/measure is verified by the patch routine.
                        save(case_dir / f"localized_termination_patched_{attempt:02d}.txt", candidate)
            else:
                report["whole_termination_opus_calls"] += 1
                trace = None
                if ENABLE_TERMINATION_GOAL_PROBES and previous and errors and not any(
                    item.get('goal') for item in analyze(errors)['issues']):
                    try:
                        trace = probe_goal(tp, definition, previous, case_dir,
                            f'termination_attempt_{attempt:02d}',
                            timeout=MAX_LEAN_SECONDS)
                        if trace:
                            print('STAGE 3.3.16: Lean trace_state supplied supplemental termination goal')
                    except Exception as exc:
                        print('STAGE 3.3.16: Optional diagnostic probe unavailable:',
                              type(exc).__name__, str(exc)[:160])
                if trace and termination_response_history and termination_response_history[-1].get('lean_checked'):
                    _prev_row = termination_response_history[-1]
                    _prev_audit = audit_termination_failure(previous, errors, definition, trace)
                    _prev_audit['recurring_goals'] = recurring_goal_evidence(_prev_audit, termination_response_history[:-1])
                    report['termination_recurring_goal_observations'] += len(_prev_audit['recurring_goals'])
                    _prev_row['stage3316_failure_audit'] = _prev_audit
                    save_json(case_dir / 'termination_response_history.json', termination_response_history)
                    save_json(case_dir / f"stage3316_failure_audit_{attempt-1:02d}.json", _prev_audit)
                raw_proof = budget.ask(
                    case=case, phase="termination", attempt=attempt,
                    system=SYS_TERMINATION,
                    prompt=(termination_prompt(definition, errors, previous, previous_issue, trace or "")
                        + termination_feedback(definition, errors, previous, termination_response_history, trace or "")
                        + (diagnostic_severity_note(case_dir, f'termination_check_{attempt-1:02d}')
                           if attempt > 1 else "")),
                    case_folder=case_dir,
                )
                candidate, previous_issue = reject_termination(raw_proof, tp, previous)
            term_action = 'local_body' if local_term else 'whole_termination'
            term_response = record_response(
                raw_proof, candidate, attempt=attempt, phase='termination',
                action=term_action, errors_before=errors, rejection=previous_issue,
                measure_source=(candidate or previous),
            )
            term_response['verdict'] = 'candidate_ready_for_lean' if candidate is not None else 'rejected_before_lean'
            # Stage 3.3.16: observed written claims are NOT proof verdicts.
            claim_audit = audit_explicit_relations(definition, raw_proof, errors)
            term_response['relation_context_audit'] = claim_audit
            save_json(case_dir / f"stage3316_relation_audit_{attempt:02d}.json", claim_audit)
            report['explicit_relation_claims_observed'] += claim_audit['claim_count']
            report['source_pattern_relation_cautions'] += claim_audit['missing_reported_relation_count']
            cross_scope = cross_scope_observations(raw_proof, 'termination', termination_response_history, term_action)
            claims_replayed = unsupported_claim_replays(raw_proof, 'termination', termination_response_history)
            term_response['cross_scope_observations'] = cross_scope
            term_response['unsupported_claim_replays'] = claims_replayed
            report['cross_scope_repetition_observations'] += len(cross_scope)
            report['unsupported_assumption_replays'] += len(claims_replayed)
            replay = repeated_failed_proof(candidate, termination_response_history) if candidate else []
            if replay:
                candidate = None
                previous_issue = ('Canonicalized complete proof was already Lean-checked and failed; '
                                  'skipping a redundant compilation. Candidate must materially change.')
                term_response.update({'candidate_accepted_for_lean': False,
                                      'rejection_reason': previous_issue,
                                      'verdict': 'canonical_replay_rejected_before_lean',
                                      'canonical_replay_observations': replay})
                report['canonical_replay_guards'] += 1
                report['duplicate_strategy_responses'] += 1
            termination_response_history.append(term_response)
            measure_metrics = termination_measure_metrics(termination_response_history)
            report.update(measure_metrics)
            report['opus_response_history_records'] += 1
            save_json(case_dir / 'termination_response_history.json', termination_response_history)
            if candidate is None:
                if contains_anonymous_name(raw_proof) and '✝' in previous_issue:
                    print('STAGE 3.3.16: Opus referenced Lean display-only anonymous hypotheses')
                print("REJECTED before compiler:", previous_issue)
                controller_event(report, case_dir, phase='termination',
                    action='local_body' if local_term else 'whole_termination',
                    verdict='rejected_before_lean', before=previous,
                    errors_before=errors, details=previous_issue)
                # Preserve actual previous compiler feedback rather than
                # converting a model formatting error into a Lean diagnostic.
                last_term_compiled = False
                continue
            old_term_candidate, old_term_errors = previous, list(errors)
            previous = candidate
            save(case_dir / f"termination_candidate_{attempt:02d}.txt", candidate)
            ok, errors = lean_check(tp, definition, candidate, case_dir,
                                    f"termination_check_{attempt:02d}")
            term_record = strategy_record(
                candidate, attempt=attempt, phase='termination', action=term_action,
                verdict='lean_passed' if ok else 'lean_failed',
                errors=errors, errors_before=old_term_errors,
            )
            termination_history.append(term_record)
            term_response.update({
                'lean_checked': True,
                'lean_verdict': 'passed' if ok else 'failed',
                'verdict': 'lean_passed' if ok else 'lean_failed',
                'progress_status': term_record['progress_status'],
                'strategy_key': term_record['strategy_key'],
            })
            # Stage 3.3.16: observe compiler failures; never alter a proof or
            # turn a diagnostic experiment into a benchmark success.
            failure_audit = audit_termination_failure(candidate, errors, definition) if not ok else {}
            failure_audit['recurring_goals'] = recurring_goal_evidence(
                failure_audit, termination_response_history[:-1]) if not ok else []
            term_response['stage3316_failure_audit'] = failure_audit
            save_json(case_dir / f'stage3316_failure_audit_{attempt:02d}.json', failure_audit)
            report['termination_scope_warnings'] += int(failure_audit.get('tactic_scope_caution', False))
            report['termination_reflexive_equality_warnings'] += int(failure_audit.get('reflexivity_caution', False))
            report['termination_division_warnings'] += int(failure_audit.get('division_normalization_caution', False))
            report['termination_recurring_goal_observations'] += len(failure_audit.get('recurring_goals', []))
            term_context = analyze_termination_context(definition, candidate, errors)
            term_response['context_issue_kinds'] = sorted({
                item['kind'] for item in term_context.get('issues', [])
            })
            report['lean_checked_strategy_records'] += 1
            save_json(case_dir / 'termination_strategy_history.json', termination_history)
            save_json(case_dir / 'termination_response_history.json', termination_response_history)
            controller_event(report, case_dir, phase='termination',
                action='local_body' if local_term else 'whole_termination',
                verdict='verified' if ok else ('new_feedback' if feedback_changed(old_term_errors, errors) else 'no_progress'),
                before=old_term_candidate, after=candidate,
                errors_before=old_term_errors, errors_after=errors,
                details='Lean checked complete translated definition and termination block')
            last_term_compiled = True
            if local_term:
                report["localized_patches_checked"] += 1
            save_json(case_dir / f"termination_diagnostics_{attempt:02d}.json",
                      {"verified": ok, "errors": errors, "localized": local_term})
            print("TERMINATION LEAN VERDICT:", "PASSED" if ok else "FAILED")
            print_errors(errors)
            if ok:
                existing_term = candidate
                if local_term:
                    report["localized_termination_lean_successes"] += 1
                break
            if compiler_unavailable(errors):
                report["status"] = "lean_unavailable"
                return report
            if ENABLE_LOCAL_CLEANUP:
                for repair in propose_termination_repairs(definition, candidate, errors):
                    report["termination_cleanup_attempts"] += 1
                    safe, reason = tp.proof_is_safe(repair.candidate, "", set())
                    if not safe:
                        print("TERMINATION CLEANUP REJECTED:", reason)
                        continue
                    print("TERMINATION SYNTAX CLEANUP:", repair.description)
                    save(case_dir / f"termination_cleanup_candidate_{attempt:02d}.txt", repair.candidate)
                    patched, patched_errors = lean_check(tp, definition, repair.candidate,
                        case_dir, f"termination_cleanup_check_{attempt:02d}")
                    controller_event(report, case_dir, phase='termination',
                        action='termination_syntax_cleanup',
                        verdict='verified' if patched else ('new_feedback' if feedback_changed(errors, patched_errors) else 'no_progress'),
                        before=candidate, after=repair.candidate,
                        errors_before=errors, errors_after=patched_errors,
                        details=repair.description)
                    print("TERMINATION CLEANUP LEAN VERDICT:", "PASSED" if patched else "FAILED")
                    print_errors(patched_errors)
                    previous = repair.candidate
                    errors = patched_errors
                    last_term_compiled = True
                    if patched:
                        existing_term = repair.candidate
                        ok = True
                        report["termination_cleanup_successes"] += 1
                    if compiler_unavailable(patched_errors):
                        report["status"] = "lean_unavailable"
                        return report
                    break
            if ok:
                break

        report["translation_verified"] = ok
        report["termination_verified"] = ok
        if not ok:
            report["status"] = "termination_not_verified"
            heading(f"{case} — STOP: no Lean-verified terminating function")
            return report

        verified_function = definition + ("\n\n" + existing_term if existing_term else "")
        save(case_dir / "VERIFIED_FUNCTION.lean", "import Mathlib\n\n" + verified_function)
        print("Lean verified the translated function; theorem header remains fixed.")

        if ENABLE_DIFFERENTIAL_TESTS:
            from differential_test import DEFAULT_CASES, run_differential
            heading(f"{case} — DIFFERENTIAL TEST: PYTHON VS LEAN")
            result = run_differential(
                source, verified_function, case, DEFAULT_CASES[case], tp.LEAN_PROJECT,
                trusted_python=True, lean_timeout=MAX_LEAN_SECONDS)
            report["differential_result"] = result
            save_json(case_dir / "differential_results.json", result)
            print(json.dumps(result, indent=2))
            if not result["passed"]:
                report["status"] = "differential_not_passed"
                print("STOP: no Opus correctness calls until the translation checks pass.")
                return report

        previous = ""
        previous_issue = ""
        errors = []
        attempted_sites: set[tuple] = set()
        last_action = ''
        progress_evidence = None
        repair_history: list[dict] = []
        response_history: list[dict] = []
        for attempt in range(1, MAX_CORRECTNESS_OPUS_CALLS + 1):
            normalized_bullet = False
            report["correctness_opus_calls"] += 1
            action, site, why = choose_correctness_repair(
                attempt, MAX_CORRECTNESS_OPUS_CALLS, previous,
                verified_function, theorem, errors, attempted_sites,
                last_action=last_action, progress=progress_evidence,
                history=response_history)
            repair_audit = repair_diagnostics(verified_function, errors)
            save_json(case_dir / f"stage3310_correctness_audit_{attempt:02d}.json", repair_audit)
            report['compiler_classification_events'] += len(repair_audit['failure_classes'])
            report["rewrite_failure_classifications"] += int(
                "rewrite_target_not_found" in repair_audit["failure_classes"])
            report["simp_timeout_classifications"] += int(
                "simplification_or_tactic_timeout" in repair_audit["failure_classes"])
            final_progress_target = (action == 'branch' and
                why.startswith('final_progress_preserving_sibling:'))
            if final_progress_target:
                report['final_progress_preserving_sibling_requests'] += 1
            if action == 'whole':
                report['whole_correctness_opus_calls'] += 1
                if attempt > 1:
                    report['whole_fallback_opus_calls'] += 1
                controller_event(report, case_dir, phase='correctness',
                    action='whole_proof', verdict='selected', before=previous,
                    errors_before=errors, details=why)
                whole_prompt = correctness_prompt(verified_function, theorem,
                                                  errors, previous, previous_issue)
                whole_prompt = _attach_correctness_goal_evidence(
                    whole_prompt, tp, verified_function, theorem, previous, errors,
                    case_dir, f"correctness_whole_attempt_{attempt:02d}", report,
                    localized=False)
                whole_prompt = _append_stage3316_fold_context(
                    whole_prompt, errors, case_dir,
                    f"correctness_whole_attempt_{attempt:02d}", report)
                whole_prompt = append_repair_strategy_feedback(
                    whole_prompt, verified_function, previous, errors,
                    response_history, phase="correctness")
                raw_proof = budget.ask(
                    case=case, phase="correctness", attempt=attempt,
                    system=SYS_CORRECTNESS,
                    prompt=whole_prompt,
                    case_folder=case_dir)
                candidate, previous_issue = reject_correctness(raw_proof, tp, previous)
            else:
                report['localized_correctness_opus_calls'] += 1
                if action == 'branch':
                    report['branch_correctness_opus_calls'] += 1
                attempted_sites.add((site.kind, site.start, site.stop,
                    sha(site.original), diagnostic_fingerprint(errors)))
                save_json(case_dir / f"localized_site_{attempt:02d}.json", site.serialize())
                old_proof = previous
                controller_event(report, case_dir, phase='correctness',
                    action=f'local_{action}', verdict='selected',
                    before=old_proof, errors_before=errors, details=why)
                local_prompt = localized_prompt(verified_function, theorem, old_proof,
                                                    site, errors, previous_issue,
                    final_progress_preserving=final_progress_target)
                if ENABLE_CORRECTNESS_GOAL_PROBES:
                    try:
                        local_prompt = _attach_correctness_goal_evidence(
                            local_prompt, tp, verified_function, theorem, old_proof, errors,
                            case_dir, f"correctness_local_attempt_{attempt:02d}", report,
                            preferred_message=site.error_message, localized=True)
                    except Exception as exc:
                        print('STAGE 3.3.16: optional localized state probe unavailable:',
                              type(exc).__name__, str(exc)[:180])
                local_prompt = _append_stage3316_fold_context(
                    local_prompt, errors, case_dir,
                    f"correctness_local_attempt_{attempt:02d}", report)
                local_prompt = append_repair_strategy_feedback(
                    local_prompt, verified_function, old_proof, errors,
                    response_history, phase="localized_correctness")
                raw_proof = budget.ask(
                    case=case, phase="localized_correctness", attempt=attempt,
                    system=SYS_CORRECTNESS_LOCAL,
                    prompt=local_prompt,
                    case_folder=case_dir)
                candidate, previous_issue, normalized_bullet = apply_structural_fragment(
                    old_proof, site, raw_proof)
                if normalized_bullet:
                    report['structural_bullet_normalizations'] += 1
                    selected_header = site.original.splitlines()[0].strip() if site and site.original else ''
                    preserves_header = '=>' in selected_header and selected_header.startswith(('·', '|'))
                    is_tactic_bullet = selected_header.startswith('·') and '=>' not in selected_header
                    if preserves_header:
                        report['branch_header_preservations'] += 1
                    if is_tactic_bullet and candidate is not None:
                        report['bullet_body_assemblies'] += 1
                    controller_event(report, case_dir, phase='correctness',
                        action=('preserve_branch_header' if preserves_header else
                                'assemble_tactic_bullet_body' if is_tactic_bullet else 'structural_fragment'),
                        verdict='prepared_for_lean' if candidate is not None else 'rejected',
                        before=old_proof, after=candidate or '', errors_before=errors,
                        details=('Preserved the original branch/case header byte-for-byte; '
                                 'inserted tactic body with relative indentation intact' if preserves_header
                                 else 'Preserved the original bullet prefix; first tactic remains after the bullet, '
                                      'peer tactics align beneath it, nested indentation is retained' if is_tactic_bullet
                                 else 'Applied bounded structural normalization; complete Lean check required'))
                if candidate is not None:
                    accepted, reason = tp.correctness_proof_is_safe(candidate, old_proof, set())
                    if not accepted:
                        candidate, previous_issue = None, reason
                    else:
                        save(case_dir / f"localized_original_proof_{attempt:02d}.txt", old_proof)
                        save(case_dir / f"localized_patched_proof_{attempt:02d}.txt", candidate)
                        print('LOCALIZED PATCH:', action,
                              f'proof indices [{site.start}:{site.stop}]; Lean recheck required')
            response_entry = record_response(
                raw_proof, candidate, attempt=attempt, phase='correctness',
                action=action, errors_before=errors, rejection=previous_issue,
            )
            strategy_text = candidate if candidate is not None else raw_proof
            similar = repeated_strategy_observations(
                strategy_text, 'correctness', errors, response_history
            )
            response_entry['similar_strategy_observations'] = similar
            response_entry['verdict'] = 'candidate_ready_for_lean' if candidate is not None else 'rejected_before_lean'
            cross_scope = cross_scope_observations(raw_proof, 'correctness', response_history, action)
            claim_replays = unsupported_claim_replays(raw_proof, 'correctness', response_history)
            response_entry['cross_scope_observations'] = cross_scope
            response_entry['unsupported_claim_replays'] = claim_replays
            report['cross_scope_repetition_observations'] += len(cross_scope)
            report['unsupported_assumption_replays'] += len(claim_replays)
            report['strategy_repetition_observations'] += len(similar)
            replay = repeated_failed_proof(candidate, response_history) if candidate else []
            response_history.append(response_entry)
            if replay:
                candidate = None
                previous_issue = ('Canonicalized complete proof already failed in Lean; '
                                  'the controller skipped another compilation.')
                response_entry.update({'candidate_accepted_for_lean': False,
                                       'rejection_reason': previous_issue,
                                       'verdict': 'canonical_replay_rejected_before_lean',
                                       'canonical_replay_observations': replay})
                report['canonical_replay_guards'] += 1
                report['duplicate_strategy_responses'] += 1
            report['opus_response_history_records'] += 1
            save_json(case_dir / 'correctness_response_history.json', response_history)

            if candidate is not None and is_repeated_strategy(candidate, repair_history):
                candidate = None
                previous_issue = (
                    "Exact normalized proof text was already submitted and failed in this run; "
                    "the controller skipped a duplicate Lean compilation."
                )
                report["duplicate_strategy_responses"] += 1
                response_entry['candidate_accepted_for_lean'] = False
                response_entry['rejection_reason'] = previous_issue
                response_entry['verdict'] = 'duplicate_rejected_before_lean'
                save_json(case_dir / 'correctness_response_history.json', response_history)
                controller_event(report, case_dir, phase="correctness",
                    action="duplicate_strategy_guard", verdict="rejected_before_lean",
                    before=previous, errors_before=errors, details=previous_issue)
            if candidate is None:
                print('REJECTED before compiler:', previous_issue)
                controller_event(report, case_dir, phase='correctness',
                    action='model_output', verdict='rejected_before_lean',
                    before=previous, errors_before=errors, details=previous_issue)
                last_action = 'whole_format_rejected'
                # Preserve the prior Lean-checked proof AND its diagnostics.
                # The textual response error is supplied separately, not as a
                # fabricated compiler report.
                continue

            initial_errors = list(errors)
            model_candidate = candidate  # preserve the exact Opus-authored text for strategy audit
            previous = candidate
            save(case_dir / f"correctness_candidate_{attempt:02d}.txt", candidate)
            full_theorem = theorem + " := " + candidate
            success, errors = lean_check(tp, verified_function, full_theorem,
                                         case_dir, f"correctness_check_{attempt:02d}")
            checked_record = strategy_record(
                model_candidate, attempt=attempt, phase="correctness", action=action,
                verdict="lean_passed" if success else "lean_failed",
                errors=errors, errors_before=initial_errors)
            repair_history.append(checked_record)
            response_entry.update({
                'lean_checked': True,
                'lean_verdict': 'passed' if success else 'failed',
                'verdict': 'lean_passed' if success else 'lean_failed',
                'progress_status': checked_record['progress_status'],
                'strategy_key': checked_record['strategy_key'],
            })
            report["repair_strategy_history_records"] = len(repair_history)
            report["lean_checked_strategy_records"] += 1
            save_json(case_dir / "repair_strategy_history.json", repair_history)
            save_json(case_dir / "correctness_response_history.json", response_history)
            if site is not None:
                report['localized_patches_checked'] += 1
                if final_progress_target:
                    report['final_progress_preserving_sibling_lean_checks'] += 1
                if normalized_bullet:
                    report['structural_bullet_patches_lean_checked'] += 1
                    selected_header = site.original.splitlines()[0].strip() if site and site.original else ''
                    is_header_branch = '=>' in selected_header and selected_header.startswith(('·', '|'))
                    is_tactic_bullet = selected_header.startswith('·') and '=>' not in selected_header
                    if is_header_branch:
                        report['branch_header_patches_lean_checked'] += 1
                    if is_tactic_bullet:
                        report['bullet_body_patches_lean_checked'] += 1
                    if success:
                        report['structural_bullet_direct_lean_successes'] += 1
                        if is_tactic_bullet:
                            report['bullet_body_direct_lean_successes'] += 1
                if success:
                    report['localized_correctness_lean_successes'] += 1
            save_json(case_dir / f"correctness_diagnostics_{attempt:02d}.json",
                      {"verified": success, "errors": errors, "action": action})
            controller_event(report, case_dir, phase='correctness',
                action=action, verdict='verified' if success else 'lean_failed',
                before=old_proof if site is not None else '', after=candidate,
                errors_before=initial_errors, errors_after=errors,
                details='Compiler verdict on complete theorem')
            print('THEOREM LEAN VERDICT:', 'PASSED' if success else 'FAILED')
            print_errors(errors)
            cleanup_kind = ''
            if not success and not compiler_unavailable(errors) and ENABLE_LOCAL_CLEANUP:
                previous, errors, success, cleanup_kind = settle_correctness_candidate(
                    tp, verified_function, theorem, previous, errors,
                    case_dir, attempt, report)
                candidate = previous
                full_theorem = theorem + ' := ' + candidate
            if not success and compiler_unavailable(errors):
                report['status'] = 'lean_unavailable'
                return report
            if site is not None and site.kind == 'branch' and not success:
                observation = analyze_branch_progress(old_proof, previous, site,
                    verified_function, theorem, initial_errors, errors)
                observation['attempt'] = attempt
                observation['editor'] = 'opus_localized_branch'
                report['branch_progress_events'].append(observation)
                save_json(case_dir / 'branch_progress_events.json',
                          report['branch_progress_events'])
                if observation['status'] == 'reported_errors_cleared_in_edited_region':
                    report['branch_error_clearance_events'] += 1
                    progress_evidence = observation
                else:
                    progress_evidence = None
                controller_event(report, case_dir, phase='correctness',
                    action='branch_diagnostic_progress', verdict=observation['status'],
                    before=old_proof, after=previous,
                    errors_before=initial_errors, errors_after=errors,
                    details=observation['reason'])
            else:
                # No inference of progress from another response/cleanup alone.
                progress_evidence = None
            last_action = action
            if success:
                # Independent final check is mandatory for all proof origins.
                again, second_errors = lean_check(tp, verified_function,
                    full_theorem, case_dir, 'independent_final_check')
                print('INDEPENDENT FINAL LEAN CHECK:', 'PASSED' if again else 'FAILED')
                print_errors(second_errors)
                if not again:
                    errors = second_errors
                    if compiler_unavailable(second_errors):
                        report['status'] = 'lean_unavailable'
                        return report
                    continue
                if final_progress_target:
                    report['final_progress_preserving_sibling_verified'] += 1
                if site is not None:
                    report['localized_correctness_final_verified'] += 1
                    if normalized_bullet:
                        report['structural_bullet_final_verified'] += 1
                        selected_header = site.original.splitlines()[0].strip() if site and site.original else ''
                        if '=>' in selected_header and selected_header.startswith(('·', '|')):
                            report['branch_header_final_verified'] += 1
                        if selected_header.startswith('·') and '=>' not in selected_header:
                            report['bullet_body_final_verified'] += 1
                verified_source = ('import Mathlib\n\n' + verified_function
                                   + '\n\n' + full_theorem + '\n')
                save(case_dir / 'check.lean', verified_source)
                save(case_dir / 'VERIFIED_FULL_PIPELINE.lean', verified_source)
                report.update({
                    'verified': True, 'theorem_verified': True,
                    'status': 'lean_verified',
                    'proof_origin': ('opus_generated_plus_localized_repair_and_cleanup'
                        if site is not None and cleanup_kind else
                        'opus_generated_plus_localized_repair' if site is not None else
                        'opus_generated_plus_local_cleanup' if cleanup_kind else
                        'opus_generated'),
                    'verified_file': str(case_dir / 'check.lean'),
                })
                heading(f'{case} — SUCCESS: COMPLETE OPUS PROOF VERIFIED BY LEAN')
                print(verified_source)
                return report
        report["status"] = "correctness_not_verified"
        heading(f"{case} — NOT VERIFIED after Opus-only proof attempts")
        return report

    except Exception as exc:
        message = f"{type(exc).__name__}: {exc}"
        report["error"] = message
        report["status"] = (
            'paused_api_error' if isinstance(exc, TransientOpusFailure) else
            'api_permanent_error' if isinstance(exc, PermanentOpusFailure) else
            'model_budget_exhausted' if 'Global Opus call budget exhausted' in message else
            'execution_error')
        print("CASE ERROR:", message)
        traceback.print_exc(file=sys.stdout)
        return report
    finally:
        report["model_calls"] = budget.count_case(case)
        report["api_transport"] = budget.case_metrics(case)
        report["proof_path_attribution"] = proof_path_attribution(report)
        report["severity_audit_files"] = len(list(case_dir.glob('*_severity_evidence.json')))
        report["correctness_goal_probe_files"] = len(list(case_dir.glob('*_goal_evidence.json')))
        report["elapsed_seconds"] = round(time.perf_counter() - started, 2)
        save_json(case_dir / "case_report.json", report)
        print("CASE AUDIT:", json.dumps(report, indent=2))


def publish_combined(tp, results: list[dict], run_folder: Path):
    verified = [r for r in results if r["verified"]]
    if not verified:
        print("No verified theorems: existing MyProject/check.lean left UNCHANGED")
        return None
    chunks = []
    for r in verified:
        src = Path(r["verified_file"]).read_text(encoding="utf-8")
        src = re.sub(r"^import Mathlib\s*\n", "", src, count=1).strip()
        chunks.append(f"-- VERIFIED ALGORITHM: {r['case']}\n" + src)
    combined = "import Mathlib\n\n" + "\n\n".join(chunks) + "\n"
    if NO_LEAN_HOLES.search(combined):
        raise ValueError("Combined artifact contains a forbidden proof hole")
    save(run_folder / "combined_candidate.lean", combined)
    # Check independently inside the current Lake project, without changing check.lean.
    file_name = f"opus_five_combined_{uuid4().hex[:12]}.lean"
    try:
        passed, errors, *_ = tp.verify(file_name, combined.replace("import Mathlib\n", "", 1),
                                        "", timeout=MAX_LEAN_SECONDS)
        print("COMBINED LEAN CHECK:", "PASSED" if passed else "FAILED")
        print_errors(errors)
        if not passed:
            raise RuntimeError("Combined file could not be compiled; project check.lean not changed")
    finally:
        (tp.LEAN_PROJECT / file_name).unlink(missing_ok=True)
    # Publish a verified run-specific check.lean only after successful compilation.
    save(run_folder / "check.lean", combined)
    if not PUBLISH_COMBINED_CHECK:
        return str(run_folder / "check.lean")

    final_path = tp.LEAN_PROJECT / "check.lean"
    backup = run_folder / "previous_project_check.lean"
    if final_path.exists():
        shutil.copy2(final_path, backup)
    shutil.copy2(run_folder / "check.lean", final_path)
    try:
        ok, errors, *_ = tp.verify("check.lean", write_to_file=False,
                                    timeout=MAX_LEAN_SECONDS)
        print("FINAL MyProject/check.lean RECHECK:", "PASSED" if ok else "FAILED")
        print_errors(errors)
        if not ok:
            raise RuntimeError("Final check.lean failed compilation")
    except Exception:
        if backup.exists():
            shutil.copy2(backup, final_path)
        else:
            final_path.unlink(missing_ok=True)
        raise
    print("COMBINED PROVEN THEOREMS:", len(verified))
    print("Open in VS Code:", final_path)
    return str(final_path)


def create_summary(run_folder: Path, rows: list[dict], budget: OpusBudget,
                   combined_path: str | None):
    summary = {
        "experiment": "original_five_opus_only_no_templates_adaptive_repair",
        "source": "fixed original Python programs and original strong theorem statements",
        "proof_strategy": "Opus-authored proofs + Stage 3.3.16 evidence-aware controller and Lean checks",
        "model": budget.model,
        "total_cases": len(CASES),
        "executed_cases": len(rows),
        "theorems_verified": sum(bool(r["verified"]) for r in rows),
        "functions_verified": sum(bool(r["translation_verified"]) for r in rows),
        "direct_opus_calls": budget.used,
        "max_opus_calls": MAX_TOTAL_OPUS_CALLS,
        "generic_proof_attempts": 0, "engineered_proof_attempts": 0,
        "schema_attempts": 0, "cached_proof_attempts": 0,
        "suffix_deletion_attempts": sum(r.get("suffix_deletion_attempts", 0) for r in rows),
        "suffix_deletion_successes": sum(r.get("suffix_deletion_successes", 0) for r in rows),
        "error_state_promotions": sum(r.get("error_state_promotions", 0) for r in rows),
        "nonprogress_repairs": sum(r.get("nonprogress_repairs", 0) for r in rows),
        "duplicate_strategy_responses": sum(r.get("duplicate_strategy_responses", 0) for r in rows),
        "induction_alignment_warnings": sum(r.get("induction_alignment_warnings", 0) for r in rows),
        "fold_goal_classifications": sum(r.get("fold_goal_classifications", 0) for r in rows),
        "rewrite_failure_classifications": sum(r.get("rewrite_failure_classifications", 0) for r in rows),
        "simp_timeout_classifications": sum(r.get("simp_timeout_classifications", 0) for r in rows),
        "termination_obligation_classifications": sum(r.get("termination_obligation_classifications", 0) for r in rows),
        "termination_measure_history_records": sum(r.get("termination_measure_history_records", 0) for r in rows),
        "termination_distinct_measure_count": sum(r.get("termination_distinct_measure_count", 0) for r in rows),
        "termination_repeated_measure_observations": sum(r.get("termination_repeated_measure_observations", 0) for r in rows),
        "termination_context_diagnostic_events": sum(r.get("termination_context_diagnostic_events", 0) for r in rows),
        "termination_measure_reconsideration_gate_events": sum(r.get("termination_measure_reconsideration_gate_events", 0) for r in rows),
        "termination_rejected_measure_memory_events": sum(r.get("termination_rejected_measure_memory_events", 0) for r in rows),
        "termination_accessor_measure_recognitions": sum(r.get("termination_accessor_measure_recognitions", 0) for r in rows),
        "cross_scope_repetition_observations": sum(r.get("cross_scope_repetition_observations", 0) for r in rows),
        "unsupported_assumption_replays": sum(r.get("unsupported_assumption_replays", 0) for r in rows),
        "canonical_replay_guards": sum(r.get("canonical_replay_guards", 0) for r in rows),
        "fold_structural_feedback_events": sum(r.get("fold_structural_feedback_events", 0) for r in rows),
        "explicit_relation_claims_observed": sum(r.get("explicit_relation_claims_observed", 0) for r in rows),
        "source_pattern_relation_cautions": sum(r.get("source_pattern_relation_cautions", 0) for r in rows),
        "termination_scope_warnings": sum(r.get("termination_scope_warnings", 0) for r in rows),
        "termination_reflexive_equality_warnings": sum(r.get("termination_reflexive_equality_warnings", 0) for r in rows),
        "termination_division_warnings": sum(r.get("termination_division_warnings", 0) for r in rows),
        "termination_recurring_goal_observations": sum(r.get("termination_recurring_goal_observations", 0) for r in rows),
        "localized_termination_goal_probe_attempts": sum(r.get("localized_termination_goal_probe_attempts", 0) for r in rows),
        "localized_termination_goal_probe_successes": sum(r.get("localized_termination_goal_probe_successes", 0) for r in rows),
        "termination_context_diagnostic_counts": {
            kind: sum((r.get("termination_context_diagnostic_counts") or {}).get(kind, 0) for r in rows)
            for kind in sorted({kind for r in rows for kind in (r.get("termination_context_diagnostic_counts") or {})})
        },
        "repair_strategy_history_records": sum(r.get("repair_strategy_history_records", 0) for r in rows),
        "opus_response_history_records": sum(r.get("opus_response_history_records", 0) for r in rows),
        "lean_checked_strategy_records": sum(r.get("lean_checked_strategy_records", 0) for r in rows),
        "strategy_repetition_observations": sum(r.get("strategy_repetition_observations", 0) for r in rows),
        "regressed_repair_events": sum(r.get("regressed_repair_events", 0) for r in rows),
        "progressing_repair_events": sum(r.get("progressing_repair_events", 0) for r in rows),
        "repeated_state_cycles": sum(r.get("repeated_state_cycles", 0) for r in rows),
        "compiler_classification_events": sum(r.get("compiler_classification_events", 0) for r in rows),
        "goal_shape_classification_counts": {
            shape: sum((r.get("goal_shape_classification_counts") or {}).get(shape, 0) for r in rows)
            for shape in sorted({shape for r in rows for shape in (r.get("goal_shape_classification_counts") or {})})
        },
        "adaptive_progress_metrics": {
            key: sum((r.get("adaptive_progress_metrics") or {}).get(key, 0) for r in rows)
            for key in sorted({key for r in rows for key in (r.get("adaptive_progress_metrics") or {})})
        },
        "branch_correctness_opus_calls": sum(r.get("branch_correctness_opus_calls", 0) for r in rows),
        "structural_bullet_normalizations": sum(r.get("structural_bullet_normalizations", 0) for r in rows),
        "structural_bullet_patches_lean_checked": sum(r.get("structural_bullet_patches_lean_checked", 0) for r in rows),
        "structural_bullet_direct_lean_successes": sum(r.get("structural_bullet_direct_lean_successes", 0) for r in rows),
        "structural_bullet_final_verified": sum(r.get("structural_bullet_final_verified", 0) for r in rows),
        "branch_header_preservations": sum(r.get("branch_header_preservations", 0) for r in rows),
        "branch_header_patches_lean_checked": sum(r.get("branch_header_patches_lean_checked", 0) for r in rows),
        "branch_header_final_verified": sum(r.get("branch_header_final_verified", 0) for r in rows),
        "bullet_body_assemblies": sum(r.get("bullet_body_assemblies", 0) for r in rows),
        "bullet_body_patches_lean_checked": sum(r.get("bullet_body_patches_lean_checked", 0) for r in rows),
        "bullet_body_direct_lean_successes": sum(r.get("bullet_body_direct_lean_successes", 0) for r in rows),
        "bullet_body_final_verified": sum(r.get("bullet_body_final_verified", 0) for r in rows),
        "redundant_clear_after_subst_attempts": sum(r.get("redundant_clear_after_subst_attempts", 0) for r in rows),
        "redundant_clear_after_subst_successes": sum(r.get("redundant_clear_after_subst_successes", 0) for r in rows),
        "branch_error_clearance_events": sum(r.get("branch_error_clearance_events", 0) for r in rows),
        "final_progress_preserving_sibling_requests": sum(r.get("final_progress_preserving_sibling_requests", 0) for r in rows),
        "final_progress_preserving_sibling_lean_checks": sum(r.get("final_progress_preserving_sibling_lean_checks", 0) for r in rows),
        "final_progress_preserving_sibling_verified": sum(r.get("final_progress_preserving_sibling_verified", 0) for r in rows),
        "whole_fallback_opus_calls": sum(r.get("whole_fallback_opus_calls", 0) for r in rows),
        "local_cleanup_attempts": sum(r.get("local_cleanup_attempts", 0) for r in rows),
        "local_cleanup_successes": sum(r.get("local_cleanup_successes", 0) for r in rows),
        "termination_cleanup_attempts": sum(r.get("termination_cleanup_attempts", 0) for r in rows),
        "termination_cleanup_successes": sum(r.get("termination_cleanup_successes", 0) for r in rows),
        "localized_correctness_opus_calls": sum(r.get("localized_correctness_opus_calls", 0) for r in rows),
        "whole_correctness_opus_calls": sum(r.get("whole_correctness_opus_calls", 0) for r in rows),
        "localized_correctness_lean_successes": sum(r.get("localized_correctness_lean_successes", 0) for r in rows),
        "localized_correctness_final_verified": sum(r.get("localized_correctness_final_verified", 0) for r in rows),
        "localized_termination_opus_calls": sum(r.get("localized_termination_opus_calls", 0) for r in rows),
        "whole_termination_opus_calls": sum(r.get("whole_termination_opus_calls", 0) for r in rows),
        "localized_termination_lean_successes": sum(r.get("localized_termination_lean_successes", 0) for r in rows),
        "localized_patches_checked": sum(r.get("localized_patches_checked", 0) for r in rows),
        "semantics_mode": SEMANTIC_MODE,
        "differential_enabled": ENABLE_DIFFERENTIAL_TESTS,
        "combined_check_file": combined_path,
        "cases": rows,
        "proof_path_counts": {path: sum(proof_path_attribution(r)['proof_path'] == path for r in rows)
            for path in ('opus_whole_only', 'opus_whole_plus_deterministic_cleanup',
                         'opus_localized_only', 'opus_localized_plus_deterministic_cleanup',
                         'other_verified_origin', 'not_verified')},
        "verified_localized_assisted_theorems": sum(
            proof_path_attribution(r)['proof_path'] in
            {'opus_localized_only', 'opus_localized_plus_deterministic_cleanup'} for r in rows),
        "severity_audit_files": sum(len(list((run_folder/'case_runs'/r['case']).glob('*_severity_evidence.json'))) for r in rows),
        "correctness_goal_probe_files": sum(len(list((run_folder/'case_runs'/r['case']).glob('*_goal_evidence.json'))) for r in rows),
        "error_aligned_probe_attempts": sum(r.get("error_aligned_probe_attempts", 0) for r in rows),
        "error_aligned_probe_states": sum(r.get("error_aligned_probe_states", 0) for r in rows),
        "error_aligned_feedback_prompts": sum(r.get("error_aligned_feedback_prompts", 0) for r in rows),
        "multi_branch_feedback_prompts": sum(r.get("multi_branch_feedback_prompts", 0) for r in rows),
        "max_distinct_cases_per_prompt": max((r.get("max_distinct_cases_per_prompt", 0) for r in rows), default=0),
        "max_distinct_states_per_prompt": max((r.get("max_distinct_states_per_prompt", 0) for r in rows), default=0),
        "multi_goal_feedback_prompts": sum(r.get("multi_goal_feedback_prompts", 0) for r in rows),
        "same_case_multi_goal_feedback_prompts": sum(r.get("same_case_multi_goal_feedback_prompts", 0) for r in rows),
        "goal_state_feedback_prompts": sum(r.get("goal_state_feedback_prompts", 0) for r in rows),
        "goal_state_feedback_facts": sum(r.get("goal_state_feedback_facts", 0) for r in rows),
        "localized_goal_state_probes": sum(r.get("localized_goal_state_probes", 0) for r in rows),
        "whole_proof_goal_state_probes": sum(r.get("whole_proof_goal_state_probes", 0) for r in rows),
        "goal_state_feedback_files": sum(len(list((run_folder/'case_runs'/r['case']).glob('*_state_feedback.json'))) for r in rows),
        "localized_goal_state_probes": sum(r.get("localized_goal_state_probes", 0) for r in rows),
        "whole_proof_goal_state_probes": sum(r.get("whole_proof_goal_state_probes", 0) for r in rows),
        "limitations": [
            "No proof success is claimed without the Lean compiler checking it.",
            "Python source and theorem statements are fixed, not generated by Opus.",
            "Lean correctness is not formal equivalence of the Python and Lean programs.",
            "Lean automatic simplification/termination remains part of the compiler; Opus authors proof text when explicit tactics are required.",
            "Model requests can take time and cost money; values count requests not tokens.",
            "Stage 2.1 local syntax cleanup is retained; counts are reported separately from model-written Stage 3 fragments.",
            "Stage 3.3.16 retains latest Lean-checked source and diagnostics, but resumes an interrupted algorithm by replaying saved Opus responses and independently rerunning Lean; it does not claim to serialize an interactive proof state.",
            "A missing Lean diagnostic at an edited source region is not a formal branch proof; progress is provisional and final validity requires full independent Lean verification.",
            "Stage 3.3.16 retains multiple distinct PRE-tactic Lean goals even when they share a case label; exact duplicate context+goal states are deduplicated. Compiler-at-failure and probe-before-tactic states remain separate observations. This supplies neither tactics nor theorem-specific lemmas.",
            "Stage 3.3.16 induction-alignment and goal-shape labels are textual diagnostics, not Lean type-checking or proof certificates.",
            "Stage 3.3.16 nested branch normalization accepts only indentation-nested branch markers; complete theorem compilation remains mandatory.",
            "Stage 3.3.16 termination-measure tracking records exact expressions and does not infer semantic equivalence between measures.",
            "Stage 3.3.16 context feedback is derived from Lean messages and cannot establish missing equalities or unavailable declarations.",
            "Underlying Anthropic SDK may perform additional internal HTTP retries which this runner cannot count.",
        ],
    }
    summary['api_transport'] = budget.metrics()
    summary['stage_version'] = STAGE3316_VERSION
    save_json(run_folder / "summary.json", summary)
    with (run_folder / "summary.csv").open("w", newline="", encoding="utf-8") as fp:
        fields = ("case", "status", "verified", "translation_verified",
                  "termination_opus_calls", "correctness_opus_calls", "model_calls",
                  "elapsed_seconds", "verified_file")
        out = csv.DictWriter(fp, fieldnames=fields)
        out.writeheader()
        for r in rows:
            out.writerow({key: r.get(key, "") for key in fields})
    return summary


@contextmanager
def exclusive_run_lock(folder: Path):
    """Prevent simultaneous resumes from corrupting the ledger or results."""
    path = folder / '.stage3316.lock'
    with path.open('a+', encoding='utf-8') as handle:
        try:
            fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise RuntimeError(f'Another process is using this run: {folder}') from exc
        yield
        fcntl.flock(handle.fileno(), fcntl.LOCK_UN)


def request_config(model: str, lean_project: Path, requested_cases, args):
    return {
        'stage_version': STAGE3316_VERSION,
        'model': model,
        'lean_project': str(Path(lean_project).resolve()),
        'all_cases': list(CASES),
        'requested_cases': list(requested_cases),
        'original_fixture_sha256': {k:list(v) for k,v in FIXTURE_SHA256.items()},
        'per_case_termination_budget': MAX_TERMINATION_OPUS_CALLS,
        'per_case_correctness_budget': MAX_CORRECTNESS_OPUS_CALLS,
        'global_logical_request_budget': MAX_TOTAL_OPUS_CALLS,
        'semantic_mode': SEMANTIC_MODE,
        'differential_testing': ENABLE_DIFFERENTIAL_TESTS,
        'local_cleanup': ENABLE_LOCAL_CLEANUP,
        'termination_goal_probe': ENABLE_TERMINATION_GOAL_PROBES,
        'correctness_goal_probe': ENABLE_CORRECTNESS_GOAL_PROBES,
        'goal_state_application_audit': True,
        'error_aligned_multi_branch_goal_probes': True,
        'multi_goal_state_identity': True,
        'proof_state_aware_repair_audit': True,
        'adaptive_progress_accounting': True,
        'strategy_history_includes_rejected_responses': True,
        'state_evidence_goal_classification': True,
        'induction_alignment_diagnostic': True,
        'goal_shape_classification': True,
        'duplicate_strategy_guard': True,
        'nested_branch_normalization': True,
        'termination_measure_history': True,
        'measure_reconsideration_gate': True,
        'compiler_context_specific_feedback': True,
        'measure_reconsideration_gate_events': True,
        'source_pattern_relation_claim_audit': True,
        'stage3316_compiler_failure_audit': True,
        'stage3316_goal_replay_diagnostic': True,
        'localized_termination_goal_probe': True,
        'max_distinct_states_per_prompt': MAX_DISTINCT_STATES,
        'severity_audit': ENABLE_SEVERITY_AUDIT,
        'publish_project_check': bool(args.publish_combined_check),
    }


def parser_options(argv=None):
    ap = argparse.ArgumentParser(description='Stage 3.3.16 adaptive resumable Opus-only Lean benchmark')
    ap.add_argument('--case', choices=CASES, help='Run ONE original algorithm in a separate, explicitly scoped experiment')
    ap.add_argument('--resume', type=Path, help='Resume an existing Stage 3.3.16 run directory')
    ap.add_argument('--max-api-retries', type=int, default=2,
                    help='Extra outer attempts per logical Opus request (default 2)')
    ap.add_argument('--retry-base-seconds', type=float, default=2.0)
    ap.add_argument('--retry-cap-seconds', type=float, default=30.0)
    ap.add_argument('--publish-combined-check', action='store_true',
                    help='Opt in to replacing MyProject/check.lean (off by default)')
    return ap.parse_args(argv)


def main(argv=None) -> int:
    global PUBLISH_COMBINED_CHECK
    args = parser_options(argv)
    PUBLISH_COMBINED_CHECK = bool(args.publish_combined_check)
    if args.max_api_retries < 0 or args.max_api_retries > 6:
        raise ValueError('max-api-retries must be between 0 and 6')
    if args.retry_base_seconds < 0 or args.retry_cap_seconds < 0:
        raise ValueError('Retry delays must be non-negative')
    if len(CASES) != 5 or len(set(CASES)) != 5:
        print('The benchmark must use exactly five different original cases')
        return 2
    is_resume = args.resume is not None
    if is_resume:
        run_folder = args.resume.expanduser().resolve()
        if not (run_folder.is_dir() and (run_folder / 'run_manifest.json').is_file()):
            raise ValueError('Resume requires an existing Stage 3.3.16 run with run_manifest.json')
        saved_manifest = json.loads((run_folder / 'run_manifest.json').read_text(encoding='utf-8'))
        requested_cases = tuple(saved_manifest['requested_cases'])
        if args.case is not None and requested_cases != (args.case,):
            raise ValueError('--case conflicts with the original run scope')
        if bool(args.publish_combined_check) != saved_manifest['publish_project_check']:
            if saved_manifest['publish_project_check']:
                raise ValueError('Resume requires original --publish-combined-check setting')
            if args.publish_combined_check:
                raise ValueError('Cannot enable publishing midway through a resumed experiment')
    else:
        requested_cases = (args.case,) if args.case else CASES
        run_folder = RUN_BASE / (datetime.now().strftime('%Y%m%d_%H%M%S_%f') + '_' + uuid4().hex[:6])
        run_folder.mkdir(parents=True, exist_ok=False)
        saved_manifest = None
    started = time.perf_counter()
    transcript = run_folder / 'full_console_transcript.txt'
    with exclusive_run_lock(run_folder):
        with transcript.open('a' if is_resume else 'w', encoding='utf-8') as fp:
            with redirect_stdout(Tee(sys.stdout, fp)):
                try:
                    from dotenv import load_dotenv
                    load_dotenv(ROOT / '.env')
                    import promptAgent as pa
                    import test as tp
                    from proto import translate  # noqa F401
                    if not tp.LEAN_PROJECT.is_dir():
                        raise RuntimeError(f'LEAN_PROJECT directory missing: {tp.LEAN_PROJECT}')
                    if not (FIXTURES.is_dir() and all(
                            (FIXTURES / f'{name}.py').is_file() and
                            (FIXTURES / f'{name}_theorem.txt').is_file() for name in CASES)):
                        raise RuntimeError(f'Five original benchmark fixture pairs missing from {FIXTURES}')
                    model = os.getenv('ANTHROPIC_MODEL', pa.MODEL)
                    if 'opus' not in model.lower():
                        raise RuntimeError(f'Selected model is not Opus: {model}')
                    if not os.getenv('ANTHROPIC_AUTH_TOKEN'):
                        raise RuntimeError('ANTHROPIC_AUTH_TOKEN missing from parser/.env')
                    check_original_fixture_hashes()
                    manifest = request_config(model, tp.LEAN_PROJECT, requested_cases, args)
                    if is_resume:
                        if manifest != saved_manifest:
                            raise RuntimeError('Run configuration/fixtures/model/Lean project drift; refusing resume')
                    else:
                        atomic_json(run_folder / 'run_manifest.json', manifest)
                    budget = OpusBudget(pa, run_folder,
                        max_retries=args.max_api_retries,
                        base_delay=args.retry_base_seconds,
                        delay_cap=args.retry_cap_seconds)
                    heading('FYP — STAGE 3.3.16, PROOF-STATE-AWARE RESUMABLE OPUS-ONLY REPAIR')
                    print('MODE:', 'RESUMING RUN' if is_resume else 'NEW RUN')
                    print('REQUESTED CASES:', ', '.join(requested_cases))
                    print('BENCHMARK SCOPE:', 'full original five' if len(requested_cases)==5 else 'focused single-case, NOT a 5-case score')
                    print('MODEL:', model, '| LEAN PROJECT:', tp.LEAN_PROJECT)
                    print('OPUS LOGICAL BUDGET:', MAX_TOTAL_OPUS_CALLS,
                          '| correctness:', MAX_CORRECTNESS_OPUS_CALLS,
                          '| termination:', MAX_TERMINATION_OPUS_CALLS)
                    print('API RETRIES (outer):', args.max_api_retries,
                          '| transport failures do not spend additional proof slots')
                    print('REPLAY:', 'saved responses are reused without new API calls; Lean checks rerun')
                    print('PUBLISH MyProject/check.lean:', bool(args.publish_combined_check))
                    print('RUN OUTPUT:', run_folder)
                    rows = []
                    paused = False
                    for case in requested_cases:
                        report_path = run_folder / 'case_runs' / case / 'case_report.json'
                        previous_report = json.loads(report_path.read_text(encoding='utf-8')) if report_path.exists() else None
                        if previous_report and previous_report.get('status') not in {
                              'paused_api_error', 'execution_error', 'api_permanent_error'}:
                            print('STAGE 3.3.16: SKIP COMPLETED CASE:', case, previous_report['status'])
                            rows.append(previous_report)
                            continue
                        atomic_json(run_folder / 'run_state.json', {
                            'status': 'running', 'current_case': case,
                            'requested_cases': list(requested_cases),
                            'completed_cases': [r['case'] for r in rows]})
                        row = run_case(case, pa, tp, budget, run_folder)
                        rows.append(row)
                        if row['status'] in {'paused_api_error','api_permanent_error','execution_error'}:
                            paused = True
                            print('STAGE 3.3.16: STOP WITH RESUMABLE CHECKPOINT:', row['status'])
                            break
                    atomic_json(run_folder / 'run_state.json', {
                        'status': 'paused' if paused else 'completed',
                        'current_case': rows[-1]['case'] if paused and rows else None,
                        'requested_cases': list(requested_cases),
                        'completed_cases': [r['case'] for r in rows if r['status'] not in {
                            'paused_api_error','api_permanent_error','execution_error'}],
                        'resume_command': f'python run_original_five_stage3_3_16.py --resume "{run_folder}"' if paused else None})
                    heading('FINAL RESULT — STAGE 3.3.16')
                    for row in rows:
                        print(f"{row['case']:<18} | {row['status']:<26} | "
                              f"logical Opus {row['model_calls']} | verified {row['verified']}")
                    if paused:
                        print('RUN PAUSED/INTERRUPTED — do NOT interpret as a completed 5-case benchmark.')
                    combined = None
                    if not paused:
                        try:
                            combined = publish_combined(tp, rows, run_folder)
                        except Exception as exc:
                            print('Combined check.lean generation failure:', exc)
                            traceback.print_exc(file=sys.stdout)
                    summary = create_summary(run_folder, rows, budget, combined)
                    infrastructure_blockers = [r['case'] for r in rows if r.get('status') in {
                        'execution_error', 'paused_api_error', 'api_permanent_error',
                        'lean_unavailable', 'model_budget_exhausted'}]
                    comparable = bool(not paused and len(requested_cases) == 5
                                      and len(rows) == 5 and not infrastructure_blockers)
                    summary.update({
                        'requested_cases': list(requested_cases),
                        'run_status': 'paused' if paused else 'completed',
                        'all_five_cases_completed': comparable,
                        'single_case_experiment': len(requested_cases) == 1,
                        'full_benchmark_comparable': comparable,
                        'infrastructure_interrupted_cases': infrastructure_blockers,
                        'api_transport': budget.metrics(),
                    })
                    atomic_json(run_folder / 'summary.json', summary)
                    print('OBSERVED VERIFIED:', summary['theorems_verified'], '/', len(rows))
                    print('MODEL TRANSPORT:', json.dumps(budget.metrics(), indent=2))
                    print('REPORT:', run_folder / 'summary.json')
                    print('CHECKPOINT:', run_folder / 'run_state.json')
                    if paused:
                        print('RESUME:', f'python run_original_five_stage3_3_16.py --resume "{run_folder}"')
                        return 3
                    return 0 if summary['theorems_verified'] == len(requested_cases) else 1
                except Exception as exc:
                    heading('SETUP/INFRASTRUCTURE ERROR — NO SUCCESS CLAIM')
                    print(f'{type(exc).__name__}: {exc}')
                    traceback.print_exc(file=sys.stdout)
                    atomic_json(run_folder / 'setup_error.json', {'error': f'{type(exc).__name__}: {exc}'})
                    return 2
                finally:
                    print('Files saved under:', run_folder)
                    print('Elapsed seconds:', round(time.perf_counter()-started, 2))


if __name__ == '__main__':
    raise SystemExit(main())
