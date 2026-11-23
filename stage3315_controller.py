"""Stage 3.3.15: ground division feedback in the translated definition + Lean.

This module only classifies actual compiler messages and optional Lean trace_state
output. It does not supply Lean tactics, lemmas, proof code, or verdicts.
"""
from __future__ import annotations

import hashlib
import re
from typing import Any, Sequence

import stage3314_controller as prior

# Preserve the public interface expected by the versioned benchmark runner.
extract_termination_measure = prior.extract_termination_measure
measure_fingerprint = prior.measure_fingerprint
normalize_measure = prior.normalize_measure
choose_correctness_repair = prior.choose_correctness_repair
assess_progress = prior.assess_progress
event_progress_metrics = prior.event_progress_metrics
enrich_goal_record = prior.enrich_goal_record
repair_diagnostics = prior.repair_diagnostics
is_repeated_strategy = prior.is_repeated_strategy
termination_measure_metrics = prior.termination_measure_metrics
repeated_strategy_observations = prior.repeated_strategy_observations
should_localize_termination = prior.should_localize_termination
measure_reconsideration_evidence = prior.measure_reconsideration_evidence
repeated_failed_proof = prior.repeated_failed_proof
audit_explicit_relations = prior.audit_explicit_relations
unsupported_claim_replays = prior.unsupported_claim_replays
cross_scope_observations = prior.cross_scope_observations
failed_goal_signatures = prior.failed_goal_signatures

_FDIV = re.compile(r'(?:\.fdiv\b|\bInt\.fdiv\b)')
_TRACE_GOAL = re.compile(r'(?ms)^\s*⊢\s*(.*?)(?=\n\s*\n|\Z)')


def actual_trace_goal_signatures(trace: str) -> list[str]:
    """Hash only literal goal targets printed by Lean trace_state.

    These are observed goals, NOT fabricated obligations or proof verdicts.
    The hash ignores whitespace formatting; it does not claim mathematical
    equivalence for different expressions.
    """
    found: list[str] = []
    for match in _TRACE_GOAL.finditer(trace or ''):
        goal = re.sub(r'\s+', ' ', match.group(1)).strip()
        if not goal:
            continue
        sha = hashlib.sha256(goal.encode('utf-8')).hexdigest()
        if sha not in found:
            found.append(sha)
    return found


def audit_termination_failure(proof: str, errors: Sequence[str],
                              definition: str = '', lean_trace: str = '') -> dict[str, Any]:
    """Upgrade Stage 3.3.14's too-strict division detector.

    Require a real arithmetic failure and .fdiv evidence *in that compiler
    message*, plus .fdiv in the immutable definition. A proof block containing
    only tactics is still eligible. Tactic success/failure is Lean's verdict.
    """
    audit = prior.audit_termination_failure(proof, errors)
    failing_messages = [str(e) for e in errors if 'omega could not prove' in str(e).lower()]
    grounded = bool(_FDIV.search(definition or '') and any(_FDIV.search(e) for e in failing_messages))
    if grounded:
        audit['division_normalization_caution'] = True
    audit['division_evidence_origin'] = ('definition_and_lean_error' if grounded else
                                          'proof_and_lean_error' if audit['division_normalization_caution']
                                          else None)
    audit['trace_goal_signatures'] = actual_trace_goal_signatures(lean_trace)
    audit['trace_goal_count'] = len(audit['trace_goal_signatures'])
    audit['observed_goal_signatures'] = list(dict.fromkeys(
        audit['failed_goal_signatures'] + audit['trace_goal_signatures']))
    audit['stage_version'] = '3.3.15'
    return audit


def recurring_goal_evidence(current_audit: dict[str, Any],
                            prior_history: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    """Exact repetition of compiler-reported targets across Lean-failed attempts.

    Never compare a current attempt against itself, and never turn a diagnostic
    fingerprint into a termination verdict.
    """
    current = set(current_audit.get('observed_goal_signatures') or [])
    results: list[dict[str, Any]] = []
    if not current:
        return results
    for item in prior_history:
        if item.get('phase') != 'termination' or not item.get('lean_checked') or item.get('lean_verdict') != 'failed':
            continue
        prev = item.get('stage3315_failure_audit') or item.get('stage3314_failure_audit') or {}
        prior_goals = set(prev.get('observed_goal_signatures') or prev.get('failed_goal_signatures') or [])
        overlap = sorted(current.intersection(prior_goals))
        if overlap:
            results.append({'prior_attempt': item.get('attempt'),
                            'repeated_goal_count': len(overlap),
                            'goal_signatures': overlap,
                            'evidence_only': True, 'not_a_proof_verdict': True})
    return results


def record_response(*args, **kwargs):
    result = prior.record_response(*args, **kwargs)
    result['stage_version'] = '3.3.15'
    return result


def strategy_record(*args, **kwargs):
    result = prior.strategy_record(*args, **kwargs)
    result['stage_version'] = '3.3.15'
    return result


def append_repair_strategy_feedback(*args, **kwargs):
    return prior.append_repair_strategy_feedback(*args, **kwargs).replace('STAGE 3.3.14', 'STAGE 3.3.15')


def fold_goal_feedback(*args, **kwargs):
    return prior.fold_goal_feedback(*args, **kwargs).replace('STAGE 3.3.14', 'STAGE 3.3.15')


def termination_feedback(definition: str, errors: Sequence[str], previous: str = '',
                         history: Sequence[dict[str, Any]] = (),
                         lean_trace: str = '') -> str:
    existing = prior.termination_feedback(definition, errors, previous, history).replace(
        'STAGE 3.3.14', 'STAGE 3.3.15')
    audit = audit_termination_failure(previous, errors, definition, lean_trace)
    notes: list[str] = []
    if audit['division_evidence_origin'] == 'definition_and_lean_error':
        notes.append('Lean reports an arithmetic failure containing an Int.fdiv expression '
                     'that originates in the fixed translated function. The proposed proof '
                     'does not yet establish the necessary division bounds or a justified '
                     'normalization. Repeating omega or unrelated simp alone does not '
                     'supply those obligations. Check the actual reported goal and hypotheses.')
    # A later simp failure is independent evidence; avoid presenting it as a math disproof.
    if any('`simp` made no progress' in str(e) for e in errors):
        notes.append('Lean explicitly reports that simplification made no progress at this '
                     'site. A different justification or established contextual equality '
                     'is required; the unchanged simplification did not discharge the goal.')
    # In the prompt the latest history row is the very proof being diagnosed;
    # do not count it as a repeated goal against itself.
    prior_attempts = list(history)
    if prior_attempts and prior_attempts[-1].get('lean_checked') and \
            prior_attempts[-1].get('phase') == 'termination':
        prior_attempts = prior_attempts[:-1]
    repeated = recurring_goal_evidence(audit, prior_attempts)
    if repeated:
        notes.append('Lean trace_state reports the same normalized goal target(s) as earlier '
                     'failed termination attempts. The textual proof changed, but this exact '
                     'obligation remains; re-evaluate which assumptions are truly available.')
    if not notes:
        return existing
    return existing + '\nSTAGE 3.3.15 COMPILER-GROUNDED FEEDBACK (diagnostic only):\n' + \
           '\n'.join('- ' + note for note in notes) + \
           '\nThese are not proof steps, a theorem-specific template, or a Lean success verdict.\n'
