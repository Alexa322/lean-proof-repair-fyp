"""Stage 3.3.13: cautious, source-backed diagnostics for termination proof repair.

This module NEVER produces Lean proof steps or theorem-specific lemmas.
Opus remains the only new proof author. Only Lean can certify success.
"""
from __future__ import annotations

import re
from typing import Any, Sequence

import stage3312_controller as previous_stage
from stage3311_diagnostics import analyze_termination_context

# Preserve the preceding controller's public contracts.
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

# A single-line `have` assertion is metadata. The right-hand proof term is
# intentionally NOT parsed, evaluated, or treated as verified.
_HAVE_LINE = re.compile(
    r"(?m)^\s*(?:[·|]\s*)?have\s+(?:(?P<name>[A-Za-z_][A-Za-z_0-9']*)\s*)?"
    r":\s*(?P<proposition>.+?)\s*:=\s*(?P<proof_start>.*)$"
)
_SOURCE_PARAM = re.compile(r"\(\s*([A-Za-z_][A-Za-z0-9_']*)\s*:\s*[^()]+\)")
_PATTERN_VAR = re.compile(r"\bpy_[A-Za-z0-9_']+\b")


def _unfence(text: str) -> str:
    text = (text or '').strip()
    m = re.search(r"```(?:lean|lean4)?\s*(.*?)```", text, re.I | re.S)
    return m.group(1).strip() if m else text


def _normalize(claim: str) -> str:
    return re.sub(r"\s+", "", claim).replace('ℤ', 'Int')


def explicit_have_assertions(text: str) -> list[dict[str, str]]:
    """Extract written `have` claims with `:= by`, `:= rfl`, or lemma terms.

    Only single-line assertions are supported; unparseable multiline
    declarations are omitted rather than guessed.
    """
    result = []
    for match in _HAVE_LINE.finditer(_unfence(text)):
        proposition = match.group('proposition').strip()
        if len(proposition) > 350 or not any(op in proposition for op in ('=', '<', '>', '≤', '≥')):
            continue
        result.append({
            'binder': match.group('name') or '',
            'proposition': proposition,
            'normalized': _normalize(proposition),
            'proof_form': 'tactic' if match.group('proof_start').strip().startswith('by') else 'term',
        })
    return result


def relation_claims(text: str) -> list[str]:
    result = []
    for item in explicit_have_assertions(text):
        if item['normalized'] not in result:
            result.append(item['normalized'])
    return result


def audit_explicit_relations(definition: str, raw_output: str,
                             errors_before: Sequence[str]) -> dict[str, Any]:
    """Relate actual Opus assertions to visible compiler context, cautiously.

    Missing *displayed* equality is not evidence that a mathematical relation
    is impossible. It indicates a justification must be supplied by Opus.
    """
    assertions = explicit_have_assertions(raw_output)
    params = set(_SOURCE_PARAM.findall(definition))
    preceding = analyze_termination_context(definition, '', list(errors_before))
    issue_kinds = {issue['kind'] for issue in preceding.get('issues', [])}
    missing_in_context = bool('pattern_relation_not_reported' in issue_kinds)
    cautions = []
    for row in assertions:
        prop = row['proposition']
        source = any(re.search(rf"\b{re.escape(p)}\b", prop) for p in params)
        pattern = bool(_PATTERN_VAR.search(prop))
        if source and pattern and missing_in_context:
            cautions.append({
                'binder': row['binder'],
                'normalized_claim': row['normalized'],
                'kind': 'source_pattern_relation_not_displayed',
                'not_a_disproof': True,
            })
    return {
        'claims': assertions,
        'claim_count': len(assertions),
        'missing_reported_relation_count': len(cautions),
        'cautions': cautions,
        'context_issue_kinds': sorted(issue_kinds),
        'compiler_derived': bool(errors_before),
        'evidence_only': True,
        'not_a_proof_verdict': True,
    }


def record_response(raw_output: str, candidate: str | None, *,
                    attempt: int, phase: str, action: str,
                    errors_before: Sequence[str], rejection: str = '',
                    measure_source: str | None = None) -> dict[str, Any]:
    row = previous_stage.record_response(raw_output, candidate,
        attempt=attempt, phase=phase, action=action,
        errors_before=errors_before, rejection=rejection,
        measure_source=measure_source)
    row['stage_version'] = '3.3.13'
    row['raw_relation_claims'] = relation_claims(raw_output)
    row['raw_explicit_assertions'] = explicit_have_assertions(raw_output)
    return row


def strategy_record(proof: str, *, attempt: int, phase: str, action: str,
                    verdict: str, errors: Sequence[str],
                    errors_before: Sequence[str] = ()) -> dict[str, Any]:
    row = previous_stage.strategy_record(proof, attempt=attempt, phase=phase,
        action=action, verdict=verdict, errors=errors,
        errors_before=errors_before)
    row['stage_version'] = '3.3.13'
    row['relation_claims'] = relation_claims(proof)
    return row


def cross_scope_observations(raw_output: str, phase: str,
                             history: Sequence[dict[str, Any]],
                             action: str | None = None) -> list[dict[str, Any]]:
    # Retain the earlier strict exact-tactic-sequence rule. Add only an
    # advisory observation for a repeated explicit assertion from a failed run.
    found = previous_stage.cross_scope_observations(raw_output, phase, history, action)
    now = set(relation_claims(raw_output))
    for row in history:
        if row.get('phase') != phase or not row.get('lean_checked') or row.get('lean_verdict') != 'failed':
            continue
        common = now & set(row.get('raw_relation_claims') or [])
        if common and not any(x.get('attempt') == row.get('attempt') for x in found):
            found.append({
                'attempt': row.get('attempt'), 'action': row.get('action'),
                'current_scope_differs': bool(action and row.get('action') != action),
                'repeated_relation_claims': sorted(common),
                'same_tactic_sequence': False,
                'lean_checked_failure': True,
                'evidence_only': True,
            })
    return found


def unsupported_claim_replays(raw_output: str, phase: str,
                              history: Sequence[dict[str, Any]]) -> list[dict[str, Any]]:
    """Advisory replays only with a prior contextual caution from Lean.

    The claim may be mathematically true: a prior proof failing is NOT proof
    that the proposition was disproven.
    """
    now = set(relation_claims(raw_output))
    result = []
    for row in history:
        if row.get('phase') != phase or not row.get('lean_checked') or row.get('lean_verdict') != 'failed':
            continue
        prior = set(row.get('raw_relation_claims') or [])
        caution = set(x.get('normalized_claim') for x in
                      (row.get('relation_context_audit') or {}).get('cautions', []))
        common = now & prior & caution
        if common:
            result.append({'prior_attempt': row.get('attempt'),
                'repeated_claims': sorted(common), 'evidence_only': True,
                'not_a_disproof': True})
    return result


def append_repair_strategy_feedback(*args, **kwargs) -> str:
    return previous_stage.append_repair_strategy_feedback(*args, **kwargs).replace(
        'STAGE 3.3.12', 'STAGE 3.3.13')


def fold_goal_feedback(*args, **kwargs) -> str:
    return previous_stage.fold_goal_feedback(*args, **kwargs).replace(
        'STAGE 3.3.12', 'STAGE 3.3.13')


def termination_feedback(definition: str, errors: Sequence[str], previous: str = '',
                         history: Sequence[dict[str, Any]] = ()) -> str:
    base = previous_stage.termination_feedback(definition, errors, previous, history)
    lines = ['\nSTAGE 3.3.13 PROOF-ASSERTION AUDIT (observations only):']
    checked = [r for r in history if r.get('phase') == 'termination'
               and r.get('lean_checked') and r.get('lean_verdict') == 'failed'][-2:]
    if not checked:
        lines.append('- No earlier Lean-failed termination assertion is recorded.')
    for row in checked:
        claims = row.get('raw_explicit_assertions') or []
        if claims:
            forms = ', '.join(f"`{x['binder'] or '(anonymous)'}`: `{x['proposition'][:160]}`"
                              for x in claims[:3])
            lines.append(f"- Attempt {row.get('attempt')} asserted {forms}; the complete proof "
                         'failed Lean checking, but that does not disprove each assertion.')
        audit = row.get('relation_context_audit') or {}
        if audit.get('missing_reported_relation_count'):
            lines.append('- Prior Lean context did not DISPLAY the source/pattern relation '
                         'claimed in the attempt. The next proof must establish any such '
                         'relation in Lean rather than assume it from variable names.')
    joined = '\n'.join(str(e) for e in errors).lower()
    if ('type mismatch' in joined or 'function expected at' in joined or
            'type expected, got' in joined):
        lines.append('- Lean reports a type/application mismatch. Check the actual '
                     'types and conclusions of the supplied terms or lemmas; a matching '
                     'tactic name alone is not a proof.')
    if 'omega could not prove' in joined:
        lines.append('- Lean did not establish the arithmetic goal. Check which '
                     'length/inequality relations are genuinely available; do not treat '
                     'this as evidence that a measure itself is invalid.')
    lines.append('These are diagnostics, NOT proof steps or theorem-specific lemmas.')
    return base.replace('STAGE 3.3.12', 'STAGE 3.3.13') + '\n'.join(lines) + '\n'
