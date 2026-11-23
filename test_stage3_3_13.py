"""Stage 3.3.13: offline, archived compiler-evidence regression tests."""
import json
import unittest
from pathlib import Path

import stage3313_controller as c
import run_original_five_stage3_3_13 as r
import run_original_five_stage3_3_12 as prev

F = json.loads((Path(__file__).resolve().parent / 'stage3313_reference_fixtures.json').read_text())


class HistoricalBinarySearchClaims(unittest.TestCase):
    def test_rfl_assertion_is_not_invisibly_lost(self):
        rows = c.explicit_have_assertions(F['attempt1'])
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]['binder'], 'h_len')
        self.assertEqual(rows[0]['proof_form'], 'term')
        self.assertIn('xs.length=', rows[0]['normalized'])

    def test_lemma_application_assertions_are_observed(self):
        rows = c.explicit_have_assertions(F['attempt3'])
        self.assertEqual(len(rows), 3)
        self.assertEqual({x['binder'] for x in rows}, {'h_drop', 'h_take'})
        self.assertTrue(all(x['proof_form'] == 'term' for x in rows))

    def test_localized_by_assertions_are_retained(self):
        rows = c.explicit_have_assertions(F['attempt2'])
        self.assertEqual([x['binder'] for x in rows], ['h1', 'h2'])
        self.assertTrue(all(x['proof_form'] == 'tactic' for x in rows))

    def test_initial_context_caution_is_not_a_disproof(self):
        audit = c.audit_explicit_relations(F['definition'], F['attempt1'], F['initial_errors'])
        self.assertEqual(audit['claim_count'], 1)
        self.assertEqual(audit['missing_reported_relation_count'], 1)
        self.assertTrue(audit['cautions'][0]['not_a_disproof'])
        self.assertTrue(audit['not_a_proof_verdict'])

    def test_no_compiler_context_no_claim_of_unavailable_relation(self):
        audit = c.audit_explicit_relations(F['definition'], F['attempt1'], [])
        self.assertEqual(audit['missing_reported_relation_count'], 0)
        self.assertEqual(audit['claim_count'], 1)

    def test_lean_failed_proof_is_not_a_disproved_assertion(self):
        row = c.record_response(F['attempt1'],F['attempt1'], attempt=1,
            phase='termination', action='whole_termination', errors_before=F['initial_errors'])
        row.update(lean_checked=True,lean_verdict='failed',
                   relation_context_audit=c.audit_explicit_relations(F['definition'],F['attempt1'],F['initial_errors']))
        feedback = c.termination_feedback(F['definition'],F['attempt1_errors'], F['attempt1'],[row])
        self.assertIn('h_len',feedback)
        self.assertIn('does not disprove each assertion',feedback)
        self.assertIn('type/application mismatch',feedback)

    def test_only_exact_repeat_with_prior_caution_is_flagged(self):
        row = c.record_response(F['attempt1'], F['attempt1'], attempt=1,
            phase='termination', action='whole_termination', errors_before=F['initial_errors'])
        row.update(lean_checked=True,lean_verdict='failed',
                   relation_context_audit=c.audit_explicit_relations(F['definition'],F['attempt1'],F['initial_errors']))
        self.assertTrue(c.unsupported_claim_replays(F['attempt1'],'termination',[row]))
        self.assertEqual(c.unsupported_claim_replays(F['attempt3'],'termination',[row]),[])

    def test_controller_does_not_generate_proof(self):
        text = Path(c.__file__).read_text()
        self.assertNotIn('termination_by xs.length\ndecreasing_by\n', text)
        self.assertNotIn('binary_search_correct',text)


class RunnerContinuity(unittest.TestCase):
    def test_new_stage_and_same_budgets(self):
        self.assertEqual(r.CASES, prev.CASES)
        self.assertEqual(r.MAX_TERMINATION_OPUS_CALLS, prev.MAX_TERMINATION_OPUS_CALLS)
        self.assertEqual(r.MAX_CORRECTNESS_OPUS_CALLS, prev.MAX_CORRECTNESS_OPUS_CALLS)
        self.assertEqual(r.FIXTURE_SHA256, prev.FIXTURE_SHA256)
        self.assertIn('stage3_3_13',str(r.RUN_BASE))
        self.assertNotEqual(str(r.RUN_BASE),str(prev.RUN_BASE))

    def test_local_termination_probe_before_model_request(self):
        source = Path(r.__file__).read_text()
        self.assertIn("f'termination_local_attempt_{attempt:02d}'",source)
        self.assertIn('+ local_trace_note',source)
        self.assertIn('stage3313_relation_audit_',source)
        self.assertIn('not a proof',source.lower())


if __name__ == '__main__':
    unittest.main()
