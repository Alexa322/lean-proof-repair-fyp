"""Stage 3.3.14 compiler-obstacle feedback. Diagnostic only, no proof generation.

The controller never injects a proof, prevalidated candidate, lemma application,
or manual diagnostic variant. Opus authors all official proofs; Lean checks each.
"""
from __future__ import annotations

import re
import hashlib
from typing import Any, Sequence
import stage3313_controller as previous_stage

# Re-export public contracts used by the unchanged runner.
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
should_localize_termination = previous_stage.should_localize_termination
measure_reconsideration_evidence = previous_stage.measure_reconsideration_evidence
repeated_failed_proof = previous_stage.repeated_failed_proof
audit_explicit_relations = previous_stage.audit_explicit_relations
unsupported_claim_replays = previous_stage.unsupported_claim_replays
cross_scope_observations = previous_stage.cross_scope_observations

_SCOPE = re.compile(r"\ball_goals\s*\{[^{}]*\}", re.S)
_REFLEXIVE_HAVE = re.compile(r"\bhave\b[^\n]*:=\s*rfl\b")
_FLOOR_DIV = re.compile(r"(?:\.fdiv\s+\d+|Int\.fdiv\b|\.fdiv\b)")
_LINE_COLUMN = re.compile(r"^line\s+\d+(?::\d+)?\s*:\s*")


def failed_goal_signatures(errors: Sequence[str]) -> list[str]:
    """Return stable hashes of actual Lean goal text; ignore source positions.

    Every recorded signature comes from text after Lean's turnstile, never
    from a guessed theorem obligation or a manually inserted proof.
    """
    seen: list[str] = []
    for raw in errors:
        msg = _LINE_COLUMN.sub('', str(raw))
        if '⊢' not in msg:
            continue
        goal = msg.split('⊢', 1)[1].strip()
        goal = re.sub(r'\s+', ' ', goal)
        if not goal:
            continue
        signature = hashlib.sha256(goal.encode('utf-8')).hexdigest()
        if signature not in seen:
            seen.append(signature)
    return seen


def audit_termination_failure(proof: str, errors: Sequence[str]) -> dict[str, Any]:
    """Observe genuine errors; do NOT infer that the mathematical claim is false."""
    joined = '\n'.join(map(str, errors)).lower()
    script = proof or ''
    return {
        'tactic_scope_caution': bool(_SCOPE.search(script) and
            'unsolved goals' in joined and 'no goals to be solved' in joined),
        'reflexivity_caution': bool(_REFLEXIVE_HAVE.search(script) and
            'type mismatch' in joined and 'rfl' in joined),
        'division_normalization_caution': bool(_FLOOR_DIV.search(script) and
            'omega could not prove' in joined),
        'failed_goal_signatures': failed_goal_signatures(errors),
        'lean_diagnostic_count': len(errors),
        'evidence_only': True,
        'not_a_proof_verdict': True,
        'not_a_measure_rejection': True,
    }


def recurring_goal_evidence(current_audit: dict[str, Any],
                            prior_history: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    """Exact normalized goal-text repeats across distinct Lean-failed attempts."""
    current = set(current_audit.get('failed_goal_signatures', []))
    found = []
    if not current:
        return found
    for old in prior_history:
        if (old.get('phase') != 'termination' or
                not old.get('lean_checked') or old.get('lean_verdict') != 'failed'):
            continue
        old_signatures = set((old.get('stage3314_failure_audit') or {}).get('failed_goal_signatures', []))
        shared = sorted(current & old_signatures)
        if shared:
            found.append({'prior_attempt': old.get('attempt'),
                'repeated_goal_count': len(shared), 'goal_signatures': shared,
                'evidence_only': True, 'not_a_proof_verdict': True})
    return found


def record_response(*args, **kwargs) -> dict[str, Any]:
    row = previous_stage.record_response(*args, **kwargs)
    row['stage_version'] = '3.3.14'
    return row


def strategy_record(*args, **kwargs) -> dict[str, Any]:
    row = previous_stage.strategy_record(*args, **kwargs)
    row['stage_version'] = '3.3.14'
    return row


def append_repair_strategy_feedback(*args, **kwargs) -> str:
    return previous_stage.append_repair_strategy_feedback(*args, **kwargs).replace('STAGE 3.3.13', 'STAGE 3.3.14')


def fold_goal_feedback(*args, **kwargs) -> str:
    return previous_stage.fold_goal_feedback(*args, **kwargs).replace('STAGE 3.3.13', 'STAGE 3.3.14')


def termination_feedback(definition: str, errors: Sequence[str], previous: str = '',
                         history: Sequence[dict[str, Any]] = ()) -> str:
    base = previous_stage.termination_feedback(definition, errors, previous, history)
    current = audit_termination_failure(previous, errors)
    # Only add observations grounded in actual Lean messages.
    warnings = []
    if current['tactic_scope_caution']:
        warnings.append('Lean reported unsolved goals inside an all_goals brace block, followed by '
            '"No goals to be solved" at a later bullet. Review tactic-block scope and '
            'whether subsequent branches can access those goals.')
    if current['reflexivity_caution']:
        warnings.append('Lean rejected an rfl justification for an asserted equality. '
            'Reflexivity requires definitional equality; establish any required relation '
            'from actual hypotheses or match context, not variable-name similarity.')
    if current['division_normalization_caution']:
        warnings.append('An omega failure occurs with Int.fdiv in the candidate. '
            'Verify whether the arithmetic expression needs a justified normalization '
            'or separate bounds before omega can close it. A normalization alone is '
            'not guaranteed sufficient.')
    # Deliberately use only prior Lean-checked failed histories to detect cycles.
    recurring = recurring_goal_evidence(current, history)
    if recurring:
        warnings.append('The same normalized Lean goal text was observed in a previous '
            'failed attempt. Changing surface tactic text alone may not address the '
            'remaining obligation; inspect the actual goal context.')
    if not warnings:
        return base.replace('STAGE 3.3.13', 'STAGE 3.3.14')
    banner = '\nSTAGE 3.3.14 COMPILER-OBSTACLE FEEDBACK (observations only):\n'
    return base.replace('STAGE 3.3.13', 'STAGE 3.3.14') + banner +         '\n'.join('- ' + item for item in warnings) +         '\nThese observations are not proof steps and do not disprove the measure.\n'
