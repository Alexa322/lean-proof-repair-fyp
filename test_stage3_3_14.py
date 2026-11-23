"""Stage 3.3.14 offline evidence and benchmark integrity tests."""
import json
import unittest
from pathlib import Path

import stage3314_controller as current
import stage3313_controller as previous_controller
import run_original_five_stage3_3_14 as runner
import run_original_five_stage3_3_13 as previous_runner

BASE = Path(__file__).resolve().parent


class FailureEvidenceTests(unittest.TestCase):
    def test_escaped_all_goals_braces_are_inferred_only_with_corresponding_lean_errors(self):
        proof = 'decreasing_by\n all_goals { simp_wf }\n · omega'
        errors = ['line 8: unsolved goals\n⊢ xs.length ≤ 1', 'line 9: No goals to be solved']
        self.assertTrue(current.audit_termination_failure(proof, errors)['tactic_scope_caution'])
        self.assertFalse(current.audit_termination_failure(proof, errors[:1])['tactic_scope_caution'])
        self.assertFalse(current.audit_termination_failure('all_goals simp_wf', errors)['tactic_scope_caution'])

    def test_rfl_type_mismatch_flag_needs_actual_matching_lean_error(self):
        proof = '  · have h : ys.length = (x :: tail).length := rfl\n    omega'
        errors = ['line 9: Type mismatch\n  rfl\nhas type ?m = ?m']
        self.assertTrue(current.audit_termination_failure(proof, errors)['reflexivity_caution'])
        self.assertFalse(current.audit_termination_failure(proof, ['Type mismatch'])['reflexivity_caution'])
        self.assertFalse(current.audit_termination_failure(proof.replace('rfl','by simp'),errors)['reflexivity_caution'])

    def test_division_caution_restricted_to_fdiv_and_omega(self):
        proof = 'termination_by ys.length\ndecreasing_by\n  omega -- xs.fdiv 2'
        errors = ['line 8: omega could not prove the goal']
        self.assertTrue(current.audit_termination_failure(proof, errors)['division_normalization_caution'])
        self.assertFalse(current.audit_termination_failure('omega',errors)['division_normalization_caution'])
        self.assertFalse(current.audit_termination_failure(proof,['line 8: type mismatch'])['division_normalization_caution'])

    def test_compiler_goal_signatures_ignore_line_numbers_and_whitespace(self):
        a=['line 23:22: unsolved goals\nxs : Nat\n⊢ xs.length < n',
           'line 23:22: unsolved goals\nxs : Nat\n⊢ 0 ≤ n']
        b=['line 41:2: unsolved goals\nxs : Nat\n⊢ xs.length  <   n',
           'line 41:2: unsolved goals\nxs : Nat\n⊢ 0 ≤ n']
        self.assertEqual(current.failed_goal_signatures(a),current.failed_goal_signatures(b))
        self.assertEqual(len(current.failed_goal_signatures(a)),2)

    def test_goal_repetition_only_after_real_prior_lean_failure(self):
        errors=['line 23:22: unsolved goals\n⊢ xs.length < ys.length']
        report=current.audit_termination_failure('omega',errors)
        row={'phase':'termination','attempt':1,'lean_checked':True,'lean_verdict':'failed',
             'stage3314_failure_audit':report}
        self.assertEqual(len(current.recurring_goal_evidence(report,[row])),1)
        self.assertEqual(current.recurring_goal_evidence(report,[{**row,'lean_verdict':'passed'}]),[])
        self.assertEqual(current.recurring_goal_evidence(report,[{**row,'lean_checked':False}]),[])
        self.assertEqual(current.recurring_goal_evidence(report,[{**row,'phase':'correctness'}]),[])

    def test_feedback_changes_only_if_supported_by_compiler(self):
        source='def testfn (ys : List Int) := ys.length'
        prev='decreasing_by\n  all_goals { simp_wf }\n  · omega'
        errors=['line 10: unsolved goals\n⊢ ys.length ≤ 3', 'line 11: No goals to be solved']
        feedback=current.termination_feedback(source,errors,prev,[])
        self.assertIn('STAGE 3.3.14 COMPILER-OBSTACLE FEEDBACK',feedback)
        self.assertIn('tactic-block scope',feedback)
        self.assertIn('not proof steps',feedback)
        self.assertNotIn('congrArg List.length',feedback)
        self.assertNotIn('Int.fdiv_eq_ediv_of_nonneg',feedback)

    def test_repeated_goal_feedback_mentions_context_not_a_new_proof(self):
        source='def other (ys : List Int) := ys.length'
        errors=['line 10: unsolved goals\n⊢ ys.length ≤ 3']
        old=current.audit_termination_failure('omega',errors)
        history=[{'phase':'termination','attempt':1,'lean_checked':True,'lean_verdict':'failed',
                  'stage3314_failure_audit':old}]
        txt=current.termination_feedback(source,errors,'omega',history)
        self.assertIn('same normalized Lean goal text',txt)

    def test_success_and_absent_errors_do_not_produce_flags(self):
        proof='decreasing_by\n all_goals { simp_wf }\n have h : a = b := rfl\n omega'
        audit=current.audit_termination_failure(proof,[])
        self.assertFalse(audit['tactic_scope_caution'])
        self.assertFalse(audit['reflexivity_caution'])
        self.assertFalse(audit['division_normalization_caution'])
        self.assertFalse(audit['failed_goal_signatures'])
        self.assertTrue(audit['not_a_proof_verdict'])


class RunnerIntegrityTests(unittest.TestCase):
    def test_same_cases_budgets_and_fixture_hashes(self):
        self.assertEqual(runner.CASES,previous_runner.CASES)
        self.assertEqual(runner.FIXTURE_SHA256,previous_runner.FIXTURE_SHA256)
        self.assertEqual(runner.MAX_TERMINATION_OPUS_CALLS,previous_runner.MAX_TERMINATION_OPUS_CALLS)
        self.assertEqual(runner.MAX_CORRECTNESS_OPUS_CALLS,previous_runner.MAX_CORRECTNESS_OPUS_CALLS)
        self.assertEqual(runner.MAX_TOTAL_OPUS_CALLS,previous_runner.MAX_TOTAL_OPUS_CALLS)
        self.assertNotEqual(runner.RUN_BASE,previous_runner.RUN_BASE)
        self.assertIn('stage3_3_14',str(runner.RUN_BASE))

    def test_compiler_audit_only_after_lean_check(self):
        text=(BASE/'run_original_five_stage3_3_14.py').read_text()
        start=text.index('            ok, errors = lean_check(tp, definition, candidate, case_dir,')
        audit=text.index('            failure_audit = audit_termination_failure(candidate, errors) if not ok else {}')
        self.assertLess(start,audit)
        self.assertIn('term_response[\'stage3314_failure_audit\'] = failure_audit',text)
        self.assertIn('termination_recurring_goal_observations',text)

    def test_controller_contains_no_case_specific_solution_or_verification_override(self):
        code=(BASE/'stage3314_controller.py').read_text()
        self.assertNotIn('binary_search',code)
        self.assertNotIn('termination_by xs.length',code)
        self.assertNotIn('Int.fdiv_eq_ediv_of_nonneg',code)
        self.assertNotIn('return True, []',code)

    def test_controller_preserves_prior_stage_contract(self):
        self.assertIs(current.audit_explicit_relations,previous_controller.audit_explicit_relations)
        self.assertIs(current.repeated_failed_proof,previous_controller.repeated_failed_proof)
        self.assertIs(current.measure_reconsideration_evidence,previous_controller.measure_reconsideration_evidence)


if __name__ == '__main__':
    unittest.main()
