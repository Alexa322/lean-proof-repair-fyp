"""Stage 3.3.16: distinguish *pre-tactic* trace_state from failed goals.

Diagnostic-only evolution of Stage 3.3.15: all official proof text still comes
from Opus and only Lean compiler responses can establish theorem verification.
No source patching, lemma provision or theorem-specific generation occurs here.
"""
from __future__ import annotations

import re
from typing import Any, Sequence
import stage3315_controller as prior

# Re-export unchanged Stage 3.3.15 controller contracts.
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
actual_trace_goal_signatures = prior.actual_trace_goal_signatures

_PIPE_FIELD = re.compile(r'\|>\s*\.\s*[A-Za-z_][A-Za-z_0-9]*')
_REFLEXIVE_HAVE = re.compile(r'\bhave\b[^\n]*:=\s*rfl\b')


def audit_termination_failure(proof: str, errors: Sequence[str],
                              definition: str = '', lean_trace: str = '') -> dict[str, Any]:
    """Keep entry-state snapshots separate from post-compiler failed goals.

    The runner's optional ``probe_goal`` injects ``trace_state`` directly after
    ``decreasing_by`` and BEFORE the proof tactics. Such targets are identical
    for all candidate proofs of the same function and measure, so they cannot
    establish a *repeated failure*. We retain them as context, never as failed
    goal identities. Only a goal literally included in a Lean error qualifies
    for the recurrence comparison.
    """
    audit = prior.audit_termination_failure(proof, errors, definition, lean_trace)
    audit['pre_tactic_goal_signatures'] = list(audit.get('trace_goal_signatures', []))
    audit['trace_goal_scope'] = 'before_candidate_tactics' if lean_trace else None
    audit['observed_goal_signatures'] = list(audit.get('failed_goal_signatures', []))
    raw = '\n'.join(map(str, errors))
    lower = raw.lower()
    list_vs_nat = ('type mismatch' in lower and
                   'has type' in lower and 'expected to have type' in lower and
                   ('list ℤ' in lower or 'list int' in lower) and
                   ('ℕ' in raw or 'nat' in lower))
    audit['pipeline_projection_type_caution'] = bool(
        list_vs_nat and _PIPE_FIELD.search(proof or ''))
    audit['assertion_type_caution'] = bool(
        'type mismatch' in lower and _REFLEXIVE_HAVE.search(proof or ''))
    audit['stage_version'] = '3.3.16'
    return audit


def recurring_goal_evidence(current_audit: dict[str, Any],
                            prior_history: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    """Compare only *failed* compiler goals, never pre-tactic trace_state.

    Compiled goal text after a turnstile in an error is acceptable evidence.
    An initial goal-state probe (even from a failed compilation) is not.
    """
    current = set(current_audit.get('failed_goal_signatures') or [])
    if not current:
        return []
    found = []
    for row in prior_history:
        if row.get('phase') != 'termination' or not row.get('lean_checked') or row.get('lean_verdict') != 'failed':
            continue
        old = (row.get('stage3316_failure_audit') or
               row.get('stage3315_failure_audit') or
               row.get('stage3314_failure_audit') or {})
        shared = sorted(current.intersection(set(old.get('failed_goal_signatures') or [])))
        if shared:
            found.append({'prior_attempt': row.get('attempt'),
                          'repeated_goal_count': len(shared),
                          'goal_signatures': shared,
                          'evidence_kind': 'post_compiler_failed_goals',
                          'evidence_only': True, 'not_a_proof_verdict': True})
    return found


def record_response(*args, **kwargs):
    row = prior.record_response(*args, **kwargs)
    row['stage_version'] = '3.3.16'
    return row


def strategy_record(*args, **kwargs):
    row = prior.strategy_record(*args, **kwargs)
    row['stage_version'] = '3.3.16'
    return row


def append_repair_strategy_feedback(*args, **kwargs):
    return prior.append_repair_strategy_feedback(*args, **kwargs).replace('STAGE 3.3.15', 'STAGE 3.3.16')


def fold_goal_feedback(*args, **kwargs):
    return prior.fold_goal_feedback(*args, **kwargs).replace('STAGE 3.3.15', 'STAGE 3.3.16')


def termination_feedback(definition: str, errors: Sequence[str], previous: str = '',
                         history: Sequence[dict[str, Any]] = (),
                         lean_trace: str = '') -> str:
    # Avoid the old controller's misleading recurrence sentence: its trace
    # comparison used entry-state targets, not goals shown *after* tactics.
    base = prior.termination_feedback(definition, errors, previous, history,
                                      lean_trace='').replace('STAGE 3.3.15', 'STAGE 3.3.16')
    audit = audit_termination_failure(previous, errors, definition, lean_trace)
    notes = []
    if audit['pipeline_projection_type_caution']:
        notes.append('Lean reports that an expression was a List where a Nat was expected, '
                     'and the candidate contains a pipeline field projection (`|> .field`). '
                     'Check how Lean parses the entire expression and its grouping. '
                     'This mismatch is a type/syntax issue; it does not establish '
                     'that any intended equality is false.')
    if audit['assertion_type_caution']:
        notes.append('A candidate containing `have ... := rfl` has a Lean type mismatch. '
                     'The compiler error does not establish that reflexivity itself '
                     'was evaluated: first check the proposition is well typed; '
                     'then independently establish any required definitional equality.')
    if lean_trace:
        notes.append('The supplemental `trace_state` was captured before the candidate '
                     'tactics. These are entry obligations, not evidence that the '
                     'same goals survived earlier proof attempts.')
    prior_attempts = list(history)
    if prior_attempts and prior_attempts[-1].get('lean_checked') and prior_attempts[-1].get('phase') == 'termination':
        prior_attempts = prior_attempts[:-1]
    repeated = recurring_goal_evidence(audit, prior_attempts)
    if repeated:
        notes.append('The same exact Lean compiler-error goal survived an earlier failed '
                     'attempt; this comparison excludes pre-tactic trace_state snapshots.')
    if not notes:
        return base
    return base + '\nSTAGE 3.3.16 GOAL-PROVENANCE AND TYPE FEEDBACK (diagnostic only):\n' + \
           '\n'.join('- ' + note for note in notes) + \
           '\nNo proof steps, replacement terms, or theorem-specific solutions are supplied.\n'
