"""Stage 3.3.15 replay/regression checks with actual Stage 3.3.14 compiler text."""
from __future__ import annotations

import json
import unittest
from pathlib import Path

import stage3314_controller as old_controller
import stage3315_controller as controller
import run_original_five_stage3_3_14 as old_runner
import run_original_five_stage3_3_15 as runner

FIXTURE = json.loads((Path(__file__).resolve().parent / 'stage315_real_binary_trace_fixtures.json').read_text())
DEFINITION = FIXTURE['definition_fragment']


def audit(attempt: int, *, trace: str = ''):
    row=FIXTURE['attempts'][str(attempt)]
    return controller.audit_termination_failure(row['proof'], row['errors'], DEFINITION, trace)


def history_row(i: int, report: dict, *, verdict: str = 'failed', checked: bool = True):
    return {'attempt':i, 'phase':'termination','lean_checked':checked,
            'lean_verdict':verdict, 'stage3315_failure_audit':report}


class RealArchivedRunReplays(unittest.TestCase):
    def test_stage314_detector_misses_actual_arithmetic_obstacle(self):
        row=FIXTURE['attempts']['1']
        self.assertFalse(old_controller.audit_termination_failure(row['proof'],row['errors'])['division_normalization_caution'])
        self.assertTrue(audit(1)['division_normalization_caution'])
        self.assertEqual(audit(1)['division_evidence_origin'],'definition_and_lean_error')

    def test_real_attempt_two_is_also_detected(self):
        self.assertTrue(audit(2)['division_normalization_caution'])

    def test_real_attempt_three_is_not_mislabeled_as_division_error(self):
        row=audit(3)
        self.assertFalse(row['division_normalization_caution'])
        self.assertIn('`simp` made no progress', FIXTURE['attempts']['3']['errors'][0])

    def test_actual_lean_trace_contains_two_distinct_targets(self):
        self.assertEqual(len(controller.actual_trace_goal_signatures(FIXTURE['trace_state'])),2)

    def test_trace_hash_stable_against_whitespace_only(self):
        t=FIXTURE['trace_state']
        self.assertEqual(controller.actual_trace_goal_signatures(t),
                         controller.actual_trace_goal_signatures(t.replace('  ', ' ')))

    def test_replayed_targets_are_detected_only_after_prior_lean_failure(self):
        previous=audit(1,trace=FIXTURE['trace_state'])
        current=audit(2,trace=FIXTURE['trace_state'])
        detected=controller.recurring_goal_evidence(current,[history_row(1,previous)])
        self.assertEqual(len(detected),1)
        self.assertEqual(detected[0]['repeated_goal_count'],2)
        self.assertEqual(controller.recurring_goal_evidence(current,[history_row(1,previous,verdict='passed')]),[])
        self.assertEqual(controller.recurring_goal_evidence(current,[history_row(1,previous,checked=False)]),[])

    def test_prompt_contains_actual_division_observation_not_a_proof(self):
        row=FIXTURE['attempts']['1']
        prompt=controller.termination_feedback(DEFINITION,row['errors'],row['proof'],[],FIXTURE['trace_state'])
        self.assertIn('STAGE 3.3.15 COMPILER-GROUNDED FEEDBACK',prompt)
        self.assertIn('Int.fdiv expression',prompt)
        self.assertNotIn('Int.fdiv_eq_ediv_of_nonneg',prompt)
        self.assertNotIn('congrArg List.length',prompt)

    def test_prompt_catches_repeat_only_if_previous_history_is_distinct(self):
        trace=FIXTURE['trace_state']
        old=audit(1,trace=trace)
        a=FIXTURE['attempts']['2']
        row=history_row(1,old)
        prompt=controller.termination_feedback(DEFINITION,a['errors'],a['proof'],[row,history_row(2,audit(2,trace=trace))],trace)
        self.assertIn('same normalized goal target(s)',prompt)
        # If a row represents the very attempt under review, exclude self-comparison.
        self_prompt=controller.termination_feedback(DEFINITION,a['errors'],a['proof'],[history_row(2,audit(2,trace=trace))],trace)
        self.assertNotIn('same normalized goal target(s)',self_prompt)

    def test_simp_no_progress_feedback_is_also_compiler_grounded(self):
        row=FIXTURE['attempts']['3']
        prompt=controller.termination_feedback(DEFINITION,row['errors'],row['proof'],[])
        self.assertIn('simplification made no progress',prompt)
        self.assertNotIn('Int.fdiv_eq_ediv_of_nonneg',prompt)

    def test_non_fdiv_definition_has_no_false_division_alert(self):
        row=FIXTURE['attempts']['1']
        other='def f (xs : List Int) := xs.length'
        report=controller.audit_termination_failure(row['proof'],row['errors'],other)
        self.assertFalse(report['division_normalization_caution'])

    def test_unrelated_error_no_division_alert(self):
        report=controller.audit_termination_failure('omega',['line 3: unknown tactic'],DEFINITION)
        self.assertFalse(report['division_normalization_caution'])

    def test_no_fabricated_goals_without_lean_turnstile(self):
        report=audit(1)
        self.assertEqual(report['trace_goal_signatures'],[])
        self.assertEqual(report['observed_goal_signatures'],[])


class RunnerBenchmarkIntegrity(unittest.TestCase):
    def test_original_benchmarks_and_request_budgets_unchanged(self):
        self.assertEqual(runner.CASES,old_runner.CASES)
        self.assertEqual(runner.FIXTURE_SHA256,old_runner.FIXTURE_SHA256)
        self.assertEqual(runner.MAX_TOTAL_OPUS_CALLS,old_runner.MAX_TOTAL_OPUS_CALLS)
        self.assertEqual(runner.MAX_TERMINATION_OPUS_CALLS,old_runner.MAX_TERMINATION_OPUS_CALLS)
        self.assertEqual(runner.MAX_CORRECTNESS_OPUS_CALLS,old_runner.MAX_CORRECTNESS_OPUS_CALLS)
        self.assertNotEqual(runner.RUN_BASE,old_runner.RUN_BASE)

    def test_new_runner_supplies_fixed_definition_and_actual_trace(self):
        code=(Path(__file__).resolve().parent/'run_original_five_stage3_3_15.py').read_text()
        self.assertIn('audit_termination_failure(candidate, errors, definition)',code)
        self.assertIn('termination_feedback(definition, errors, old_term, termination_response_history, local_trace or "")',code)
        self.assertIn('termination_feedback(definition, errors, previous, termination_response_history, trace or "")',code)
        self.assertIn('save_json(case_dir / \'termination_response_history.json\', termination_response_history)',code)

    def test_controller_never_hardcodes_a_theorem_specific_proof(self):
        code=(Path(__file__).resolve().parent/'stage3315_controller.py').read_text()
        self.assertNotIn('binary_search',code)
        self.assertNotIn('Int.fdiv_eq_ediv_of_nonneg',code)
        self.assertNotIn('termination_by xs.length',code)
        self.assertNotIn('return True, []',code)


if __name__=='__main__':
    unittest.main()
