"""Stage 3.3.10 offline regression tests.

Compiler messages in these tests are synthetic fixtures. The tests validate
progress classification, strategy bookkeeping and controller choices only;
they do not claim that any Lean theorem has been proved.
"""
from __future__ import annotations

import unittest
from unittest.mock import patch

import stage3310_controller as adaptive
import run_original_five_stage3_3_10 as runner
import run_original_five_stage3_3_9 as runner339
from stage31_localized_repair import Site


ERR_A = [
    "line 20:4: unsolved goals\nn : Nat\n⊢ f (n + 1) = n"
]
ERR_A_SHIFTED = [
    "line 28:4: unsolved goals\nn : Nat\n⊢ f (n + 1) = n"
]
ERR_REDUCED = [
    "line 28:4: unsolved goals\nn : Nat\n⊢ f (n + 1) = n"
]
ERR_B = ERR_A + [
    "line 31:4: unknown identifier 'badName'",
]
ERR_C = [
    "line 28:4: unsolved goals\nn : Nat\n⊢ g (n + 1) = n"
]


class ProgressClassificationTests(unittest.TestCase):
    def test_line_number_shift_does_not_count_as_progress(self):
        result = adaptive.assess_progress(ERR_A, ERR_A_SHIFTED)
        self.assertEqual(result["status"], "no_progress")
        self.assertEqual(result["before_fingerprint"], result["after_fingerprint"])

    def test_removed_issue_is_reported_as_progress(self):
        result = adaptive.assess_progress(ERR_B, ERR_REDUCED)
        self.assertEqual(result["status"], "diagnostics_reduced")
        self.assertEqual(result["after_issue_count"], 1)
        self.assertGreater(result["cleared_diagnostic_instances"], 0)

    def test_added_diagnostics_are_reported_as_regression(self):
        result = adaptive.assess_progress(ERR_REDUCED, ERR_B)
        self.assertEqual(result["status"], "regressed")
        self.assertGreater(result["after_issue_count"], result["before_issue_count"])

    def test_changed_goal_same_issue_count_is_not_no_progress(self):
        result = adaptive.assess_progress(ERR_A, ERR_C)
        self.assertEqual(result["status"], "changed_diagnostics")

    def test_success_requires_explicit_lean_verdict(self):
        result = adaptive.assess_progress(ERR_A, [], lean_success=True)
        self.assertEqual(result["status"], "verified")
        self.assertFalse(result["not_a_proof_verdict"])

    def test_empty_error_lists_without_success_are_inconclusive(self):
        result = adaptive.assess_progress([], [])
        self.assertEqual(result["status"], "inconclusive_no_reported_diagnostics")
        self.assertTrue(result["not_a_proof_verdict"])


class ResponseHistoryTests(unittest.TestCase):
    def test_rejected_response_is_still_recorded(self):
        record = adaptive.record_response(
            "not a fenced Lean block", None, attempt=2, phase="correctness",
            action="whole", errors_before=ERR_A, rejection="could not extract proof",
        )
        self.assertFalse(record["candidate_accepted_for_lean"])
        self.assertFalse(record["lean_checked"])
        self.assertEqual(record["progress_status"], "not_checked")
        self.assertTrue(record["response_sha256"])

    def test_similar_tactic_signature_is_advisory_and_diagnostic_scoped(self):
        history = [{
            "phase": "correctness",
            "tactic_signature": ["induction", "simp"],
            "diagnostics_before": adaptive.diagnostic_snapshot(ERR_A)["fingerprint"],
            "progress_status": "no_progress",
            "attempt": 1,
            "action": "whole",
        }]
        matches = adaptive.repeated_strategy_observations(
            "by\n  induction n with\n  | zero => simp", "correctness", ERR_A, history
        )
        self.assertEqual(len(matches), 1)
        self.assertEqual(adaptive.repeated_strategy_observations(
            "by\n  induction n with\n  | zero => simp", "correctness", ERR_C, history
        ), [])

    def test_same_tactic_names_under_different_phase_are_not_same_strategy(self):
        history = [{
            "phase": "termination",
            "tactic_signature": ["omega"],
            "diagnostics_before": adaptive.diagnostic_snapshot(ERR_A)["fingerprint"],
            "progress_status": "no_progress",
        }]
        self.assertEqual(adaptive.repeated_strategy_observations(
            "by\n  omega", "correctness", ERR_A, history
        ), [])

    def test_checked_strategy_contains_before_after_progress(self):
        record = adaptive.strategy_record(
            "by\n  omega", attempt=2, phase="correctness", action="whole",
            verdict="lean_failed", errors=ERR_A_SHIFTED, errors_before=ERR_A,
        )
        self.assertEqual(record["progress_status"], "no_progress")
        self.assertTrue(record["diagnostics_before"])
        self.assertTrue(record["diagnostics_after"])


    def test_localized_prompt_uses_correctness_response_history(self):
        history = [{
            "phase": "correctness", "attempt": 1, "action": "whole",
            "verdict": "lean_failed", "progress_status": "no_progress",
            "tactic_signature": ["simp"], "failure_classes": [],
        }]
        prompt = adaptive.append_repair_strategy_feedback(
            "base prompt", "def f (n : Nat) := n", "by\n  simp",
            ERR_A, history, phase="localized_correctness",
        )
        self.assertIn("STAGE 3.3.10 ADAPTIVE REPAIR HISTORY", prompt)
        self.assertIn("no_progress", prompt)

    def test_termination_feedback_includes_prior_no_progress(self):
        history = [{
            "phase": "termination", "attempt": 2, "action": "local_body",
            "verdict": "lean_failed", "progress_status": "no_progress",
            "tactic_signature": ["omega"],
            "diagnostics_before": adaptive.diagnostic_snapshot(ERR_A)["fingerprint"],
        }]
        prompt = adaptive.termination_feedback(
            "def f (xs : List Int) := f xs.tail", ERR_A, "decreasing_by\n  omega", history
        )
        self.assertIn("same compiler diagnostics", prompt)


class AdaptiveSelectionTests(unittest.TestCase):
    def test_localized_no_progress_escalates_to_whole_proof(self):
        history = [{
            "phase": "correctness", "action": "branch",
            "progress_status": "no_progress",
        }]
        action, site, reason = adaptive.choose_correctness_repair(
            2, 4, "by\n  · simp", "def f (n : Nat) := n",
            "theorem t : True", ERR_A, set(), last_action="branch",
            history=history,
        )
        self.assertEqual(action, "whole")
        self.assertIsNone(site)
        self.assertIn("no_progress", reason)

    def test_whole_proof_no_progress_can_switch_to_distinct_local_site(self):
        fake_site = Site(
            kind="branch", start=1, stop=2, start_line=20, indent="  ",
            original="  · omega", error_kind="unsolved_goals",
            error_message="fixture", reported_goal=None,
            reported_hypotheses=(), reported_case=None,
            preceding_sha256="a", following_sha256="b",
        )
        history = [{
            "phase": "correctness", "action": "whole",
            "progress_status": "no_progress",
        }]
        with patch.object(adaptive, "select_site", return_value=fake_site):
            action, site, reason = adaptive.choose_correctness_repair(
                2, 4, "by\n  · omega", "def f (n : Nat) := n",
                "theorem t : True", ERR_A, set(), last_action="whole",
                history=history,
            )
        self.assertEqual(action, "branch")
        self.assertIs(site, fake_site)
        self.assertIn("scope change", reason)

    def test_final_budget_slot_remains_whole_proof(self):
        history = [{
            "phase": "correctness", "action": "whole",
            "progress_status": "no_progress",
        }]
        action, site, _ = adaptive.choose_correctness_repair(
            4, 4, "by\n  simp", "def f (n : Nat) := n",
            "theorem t : True", ERR_A, set(), history=history,
        )
        self.assertEqual(action, "whole")
        self.assertIsNone(site)

    def test_progress_metrics_are_derived_from_controller_events(self):
        events = [
            {"phase": "correctness", "progress_status": "no_progress"},
            {"phase": "termination", "progress_status": "regressed"},
            {"phase": "correctness", "progress_status": "diagnostics_reduced"},
            {"phase": "correctness", "verdict": "selected"},
        ]
        metrics = adaptive.event_progress_metrics(events)
        self.assertEqual(metrics["nonprogress_repair_events"], 1)
        self.assertEqual(metrics["regressed_repair_events"], 1)
        self.assertEqual(metrics["progressing_repair_events"], 1)
        self.assertEqual(metrics["lean_checked_repair_events"], 3)


class EvidenceClassificationTests(unittest.TestCase):
    def test_fold_goal_is_classified_from_actual_trace_record(self):
        record = {
            "pre_tactic_goal": "List.foldl f xs = List.foldl f ys",
            "pre_tactic_hypotheses": [],
            "raw_lean_state": "⊢ List.foldl f xs = List.foldl f ys",
        }
        enriched = adaptive.enrich_goal_record(record, "def f (xs : List Int) := xs")
        self.assertEqual(enriched["goal_shape"], "list_fold_equality")
        self.assertTrue(enriched["evidence_only"])

    def test_factorial_induction_alignment_is_exposed_in_state_record(self):
        record = {
            "pre_tactic_goal": "factorial (n - 1) = 1",
            "pre_tactic_hypotheses": [{
                "name": "ih",
                "type": "∀ (m : Nat), factorial n = Int.ofNat (Nat.factorial m)",
            }],
        }
        enriched = adaptive.enrich_goal_record(
            record, "def factorial (n : Int) := if n <= 1 then 1 else n * factorial (n - 1)"
        )
        self.assertTrue(enriched["induction_alignment_facts"])
        self.assertTrue(enriched["not_a_proof_verdict"])


class RunnerCompatibilityTests(unittest.TestCase):
    def test_stage_version_and_run_folder(self):
        self.assertEqual(runner.STAGE3310_VERSION, "3.3.10")
        self.assertTrue(runner.RUN_BASE.name.endswith("stage3_3_10"))

    def test_original_cases_and_budgets_unchanged(self):
        self.assertEqual(runner.CASES, runner339.CASES)
        self.assertEqual(runner.MAX_TERMINATION_OPUS_CALLS, runner339.MAX_TERMINATION_OPUS_CALLS)
        self.assertEqual(runner.MAX_CORRECTNESS_OPUS_CALLS, runner339.MAX_CORRECTNESS_OPUS_CALLS)
        self.assertEqual(runner.MAX_TOTAL_OPUS_CALLS, runner339.MAX_TOTAL_OPUS_CALLS)

    def test_fixture_hashes_unchanged(self):
        self.assertEqual(runner.FIXTURE_SHA256, runner339.FIXTURE_SHA256)

    def test_runner_uses_adaptive_controller(self):
        import inspect
        source = inspect.getsource(runner)
        self.assertIn("from stage3310_controller import", source)
        self.assertIn("event_progress_metrics", source)
        self.assertIn("correctness_response_history.json", source)
        self.assertIn("termination_strategy_history.json", source)

    def test_manifest_records_new_adaptive_features(self):
        import inspect
        source = inspect.getsource(runner.request_config)
        self.assertIn("'adaptive_progress_accounting': True", source)
        self.assertIn("'strategy_history_includes_rejected_responses': True", source)


if __name__ == "__main__":
    unittest.main(verbosity=2)
