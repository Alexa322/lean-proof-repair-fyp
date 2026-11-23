"""Regression tests for Stage 3.3.16, replaying actual Stage 3.3.15 artifacts."""
import json
import unittest
from pathlib import Path

import stage3315_controller as old
import stage3316_controller as controller
import run_original_five_stage3_3_15 as old_runner
import run_original_five_stage3_3_16 as runner

FIXTURE = json.loads((Path(__file__).resolve().parent / 'stage316_real_binary_trace_fixtures.json').read_text())
DEFINITION = FIXTURE['definition']
PROOF = FIXTURE['attempt_3_proof']
ERRORS = FIXTURE['attempt_3_errors']
TRACE = FIXTURE['initial_trace']


def history(attempt, audit, *, verdict='failed', checked=True):
    return {'attempt':attempt,'phase':'termination','lean_checked':checked,
            'lean_verdict':verdict,'stage3316_failure_audit':audit}


class GroundedFeedbackTests(unittest.TestCase):
    def test_real_run_has_list_nat_mismatch_and_pipe(self):
        audit=controller.audit_termination_failure(PROOF,ERRORS,DEFINITION)
        self.assertTrue(audit['pipeline_projection_type_caution'])
        self.assertTrue(audit['assertion_type_caution'])

    def test_real_failure_feedback_does_not_say_rfl_was_disproved(self):
        prompt=controller.termination_feedback(DEFINITION,ERRORS,PROOF,[])
        self.assertIn('List where a Nat was expected',prompt)
        self.assertIn('compiler error does not establish that reflexivity itself',prompt)
        self.assertNotIn('rfl is false',prompt)

    def test_no_precedence_warning_without_compiler_error(self):
        audit=controller.audit_termination_failure(PROOF,['line 1: tactic failed'],DEFINITION)
        self.assertFalse(audit['pipeline_projection_type_caution'])

    def test_no_precedence_warning_without_pipe(self):
        audit=controller.audit_termination_failure(PROOF.replace('|>.length','.length'),ERRORS,DEFINITION)
        self.assertFalse(audit['pipeline_projection_type_caution'])

    def test_no_reflexivity_warning_without_rfl(self):
        audit=controller.audit_termination_failure(PROOF.replace(':= rfl',':= by omega'),ERRORS,DEFINITION)
        self.assertFalse(audit['assertion_type_caution'])

    def test_trace_is_marked_as_pre_tactic_not_failed(self):
        audit=controller.audit_termination_failure(PROOF,ERRORS,DEFINITION,TRACE)
        self.assertEqual(audit['trace_goal_scope'],'before_candidate_tactics')
        self.assertEqual(len(audit['pre_tactic_goal_signatures']),2)
        self.assertEqual(audit['failed_goal_signatures'],[])
        self.assertEqual(audit['observed_goal_signatures'],[])

    def test_identical_entry_trace_does_not_trigger_false_recurrence(self):
        first=controller.audit_termination_failure('all_goals simp_wf',FIXTURE['attempt_2_errors'],DEFINITION,TRACE)
        second=controller.audit_termination_failure(PROOF,ERRORS,DEFINITION,TRACE)
        self.assertEqual(controller.recurring_goal_evidence(second,[history(2,first)]),[])
        msg=controller.termination_feedback(DEFINITION,ERRORS,PROOF,[history(2,first)],TRACE)
        self.assertIn('entry obligations, not evidence',msg)
        self.assertNotIn('same exact Lean compiler-error goal',msg)
        self.assertNotIn('same normalized goal target(s)',msg)

    def test_actual_post_compiler_goals_are_comparable(self):
        e=['line 20: unsolved goals\nx : ℤ\n⊢ x = x']
        one=controller.audit_termination_failure('first',e,DEFINITION,TRACE)
        two=controller.audit_termination_failure('second',e,DEFINITION,TRACE)
        repeats=controller.recurring_goal_evidence(two,[history(1,one)])
        self.assertEqual(len(repeats),1)
        self.assertEqual(repeats[0]['evidence_kind'],'post_compiler_failed_goals')
        self.assertEqual(repeats[0]['repeated_goal_count'],1)

    def test_only_lean_checked_failed_history_counts(self):
        e=['line 20: unsolved goals\nx : ℤ\n⊢ x = x']
        one=controller.audit_termination_failure('first',e,DEFINITION)
        two=controller.audit_termination_failure('second',e,DEFINITION)
        self.assertEqual(controller.recurring_goal_evidence(two,[history(1,one,verdict='passed')]),[])
        self.assertEqual(controller.recurring_goal_evidence(two,[history(1,one,checked=False)]),[])

    def test_no_fabricated_goals_without_turnstile(self):
        a=controller.audit_termination_failure(PROOF,ERRORS,DEFINITION)
        self.assertEqual(controller.recurring_goal_evidence(a,[]),[])


class ScientificIntegrityTests(unittest.TestCase):
    def test_fixtures_budgets_and_cases_unmodified(self):
        self.assertEqual(runner.CASES,old_runner.CASES)
        self.assertEqual(runner.FIXTURE_SHA256,old_runner.FIXTURE_SHA256)
        self.assertEqual(runner.MAX_TERMINATION_OPUS_CALLS,old_runner.MAX_TERMINATION_OPUS_CALLS)
        self.assertEqual(runner.MAX_CORRECTNESS_OPUS_CALLS,old_runner.MAX_CORRECTNESS_OPUS_CALLS)
        self.assertEqual(runner.MAX_TOTAL_OPUS_CALLS,old_runner.MAX_TOTAL_OPUS_CALLS)
        self.assertNotEqual(runner.RUN_BASE,old_runner.RUN_BASE)

    def test_runner_wires_new_module_and_audits(self):
        s=(Path(__file__).resolve().parent/'run_original_five_stage3_3_16.py').read_text()
        self.assertIn('from stage3316_controller import',s)
        self.assertIn("case_dir / f'stage3316_failure_audit_{attempt:02d}.json'",s)
        self.assertIn('termination_feedback(definition, errors, previous, termination_response_history, trace or "")',s)

    def test_controller_contains_no_hardcoded_solution(self):
        s=(Path(__file__).resolve().parent/'stage3316_controller.py').read_text()
        for phrase in ('binary_search','Int.fdiv_eq_ediv_of_nonneg', 'congrArg List.length', 'termination_by xs.length'):
            self.assertNotIn(phrase,s)


if __name__ == '__main__':
    unittest.main()
