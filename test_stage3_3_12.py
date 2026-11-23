"""Stage 3.3.12 regression tests: archived evidence, no API or Lean required.

Passing validates controller behaviour only, not proof correctness.
"""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

import stage3312_controller as c
import run_original_five_stage3_3_12 as r
import run_original_five_stage3_3_11 as prev

F = json.loads((Path(__file__).resolve().parent/'stage3312_reference_fixtures.json').read_text())


def response(raw, *, attempt, action, phase='termination', errors=(), candidate=None, reason=''):
    return c.record_response(raw, candidate, attempt=attempt, phase=phase,
        action=action, errors_before=list(errors), rejection=reason)


class RejectedMeasureMemory(unittest.TestCase):
    def test_archived_factorial_first_response_keeps_measure(self):
        first=response(F['factorial']['raw_rejected'], attempt=1, action='whole_termination',
                       reason=F['factorial']['rejection_reason'])
        self.assertEqual(first['termination_measure'],'n.natAbs')
        self.assertFalse(first['lean_checked'])
        self.assertIsNone(first['lean_verdict'])
        text=c.termination_feedback(F['factorial']['definition'],[], '',[first])
        self.assertIn('n.natAbs',text)
        self.assertIn('rejected BEFORE Lean',text)
        self.assertIn('h✝',text)

    def test_rejected_response_does_not_count_as_compiler_failure(self):
        first=response(F['factorial']['raw_rejected'],attempt=1,action='whole_termination')
        error=['omega could not prove: sizeOf (n-1) < sizeOf n']
        e=c.measure_reconsideration_evidence(F['factorial']['definition'],'',error,[first])
        self.assertFalse(e['triggered'])
        self.assertFalse(e['lean_checked_failed_measure'])

    def test_n_natabs_resolves_declared_int_parameter(self):
        e=c.measure_parameter_evidence(F['factorial']['definition'],'n.natAbs')
        self.assertEqual((e['parameter'],e['parameter_type'],e['accessor']),('n','Int','natAbs'))

    def test_scalar_sizeof_gate_requires_checked_failure(self):
        proof='termination_by n.natAbs\ndecreasing_by\n  omega'
        checked=response(proof,attempt=2,action='whole_termination',candidate=proof)
        checked.update(lean_checked=True, lean_verdict='failed')
        errors=['omega could not prove: sizeOf (n - 1) < sizeOf n']
        e=c.measure_reconsideration_evidence(F['factorial']['definition'],proof,errors,[checked])
        self.assertTrue(e['triggered'])
        self.assertEqual(e['measure_type'],'Int')
        self.assertFalse(c.should_localize_termination(2,3,F['factorial']['definition'],proof,errors,[checked]))

    def test_sizeof_absent_does_not_force_gate(self):
        proof='termination_by n.natAbs\ndecreasing_by\n  omega'
        checked=response(proof,attempt=2,action='whole_termination',candidate=proof)
        checked.update(lean_checked=True,lean_verdict='failed')
        e=c.measure_reconsideration_evidence(F['factorial']['definition'],proof,F['factorial']['observed_errors'],[checked])
        self.assertFalse(e['triggered'])

    def test_list_length_not_scalar_sizeof_gate(self):
        proof='termination_by xs.length\ndecreasing_by\n  omega'
        e=c.measure_reconsideration_evidence(F['binary_search']['definition'],proof,
            ['omega could not prove: sizeOf xs < sizeOf ys'])
        self.assertFalse(e['triggered'])


class CrossScopeRepetition(unittest.TestCase):
    def test_archived_binary_claim_extracts_actual_assertion(self):
        claims=c.relation_claims(F['binary_search']['localized_second'])
        self.assertIn('xs.length=py_tail_2.length+1',claims)

    def test_repeated_failed_pattern_across_scopes_is_flagged(self):
        text=F['binary_search']['localized_second']
        prev=response(text,attempt=2,action='local_body',candidate='termination_by xs.length\ndecreasing_by\n'+text)
        prev.update(lean_checked=True,lean_verdict='failed',progress_status='no_progress',
                    context_issue_kinds=['unverified_pattern_variable_relation'])
        incoming='termination_by xs.length\ndecreasing_by\n'+text
        observations=c.cross_scope_observations(incoming,'termination',[prev],action='whole_termination')
        self.assertTrue(observations)
        self.assertTrue(observations[0]['current_scope_differs'])
        self.assertIn('xs.length=py_tail_2.length+1',observations[0]['repeated_relation_claims'])
        claims=c.unsupported_claim_replays(incoming,'termination',[prev])
        self.assertTrue(claims)

    def test_canonical_guard_skips_only_reused_failed_whole_proof(self):
        first='termination_by xs.length\ndecreasing_by\n  have h_len : xs.length = py_tail_2.length + 1 := by simp\n  omega'
        second='termination_by xs.length\ndecreasing_by\n  have hyp : xs.length = py_tail_2.length + 1 := by simp\n  omega'
        checked=response(first,attempt=1,action='whole_termination',candidate=first)
        checked.update(lean_checked=True,lean_verdict='failed')
        self.assertTrue(c.repeated_failed_proof(second,[checked]))
        different=second.replace(' := by simp', ' := by omega')
        self.assertFalse(c.repeated_failed_proof(different,[checked]))
        checked['lean_checked']=False
        self.assertFalse(c.repeated_failed_proof(second,[checked]))

    def test_claims_without_lean_context_warning_not_called_unsupported(self):
        text=F['binary_search']['localized_second']
        checked=response(text,attempt=2,action='local_body',candidate=text)
        checked.update(lean_checked=True,lean_verdict='failed',context_issue_kinds=[])
        self.assertFalse(c.unsupported_claim_replays(text,'termination',[checked]))

    def test_shared_omega_is_not_an_automatic_replay(self):
        first='termination_by xs.length\ndecreasing_by\n  simp_wf\n  omega'
        second='termination_by xs.length\ndecreasing_by\n  simp_wf\n  omega\n  assumption'
        prev=response(first,attempt=1,action='whole_termination',candidate=first)
        prev.update(lean_checked=True,lean_verdict='failed')
        self.assertFalse(c.repeated_failed_proof(second,[prev]))


class StructuralFoldContext(unittest.TestCase):
    def test_archived_maximum_acc_goal_gets_structural_feedback(self):
        data=F['maximum_acc']
        text=c.fold_goal_feedback(data['errors'],data['state_records'])
        self.assertIn('List.foldl',text)
        self.assertIn('initial accumulators',text)
        self.assertIn('not a proof',text.lower())

    def test_no_synthetic_goal_when_evidence_is_missing(self):
        self.assertEqual(c.fold_goal_feedback(['unknown identifier Foo']), '')

    def test_runner_can_append_from_saved_lean_state_without_compiler(self):
        with tempfile.TemporaryDirectory() as d:
            folder=Path(d)
            (folder/'example_state_feedback.json').write_text(json.dumps({
                'pre_tactic_states':F['maximum_acc']['state_records']}))
            report={'fold_structural_feedback_events':0}
            actual=r._append_stage3312_fold_context('original prompt',[],folder,'example',report)
            self.assertIn('STRUCTURAL FOLD-GOAL',actual)
            self.assertEqual(report['fold_structural_feedback_events'],1)


class RunnerCompatibility(unittest.TestCase):
    def test_original_five_budgets_and_fixtures_unchanged(self):
        self.assertEqual(r.CASES,prev.CASES)
        self.assertEqual(r.FIXTURE_SHA256,prev.FIXTURE_SHA256)
        self.assertEqual(r.MAX_TERMINATION_OPUS_CALLS,prev.MAX_TERMINATION_OPUS_CALLS)
        self.assertEqual(r.MAX_CORRECTNESS_OPUS_CALLS,prev.MAX_CORRECTNESS_OPUS_CALLS)
        self.assertEqual(r.MAX_TOTAL_OPUS_CALLS,prev.MAX_TOTAL_OPUS_CALLS)
        r.check_original_fixture_hashes()

    def test_new_version_and_separate_run_folder(self):
        self.assertEqual(r.STAGE3312_VERSION,'3.3.12')
        self.assertEqual(r.RUN_BASE.name,'opus_only_five_stage3_3_12')
        self.assertNotEqual(r.RUN_BASE,prev.RUN_BASE)

    def test_pending_api_error_checkpoint_is_not_pretend_success(self):
        # The archived binary-search run is paused in Stage 3.3.11. Stage
        # 3.3.12 uses a new folder; it never rewrites an old checkpoint.
        args=r.parser_options(['--case','binary_search'])
        self.assertEqual(args.case, 'binary_search')
        self.assertIsNone(args.resume)
        self.assertFalse(args.publish_combined_check)
        self.assertFalse(r.PUBLISH_COMBINED_CHECK)


if __name__=='__main__':
    unittest.main()
