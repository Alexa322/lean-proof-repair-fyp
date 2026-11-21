"""Stage 3.3.11 offline regression tests.

Compiler output is synthetic or copied as short fixtures from prior run logs.
These tests validate controller decisions and diagnostic bookkeeping only.
"""
from __future__ import annotations

import inspect
import unittest

import stage3311_controller as adaptive
import stage3311_diagnostics as diagnostics
import run_original_five_stage3_3_11 as runner
import run_original_five_stage3_3_10 as runner3310


FACTORIAL_DEFINITION = """def factorial (n : Int) : Int :=
  if decide (n <= 0) then 1 else n * factorial (n - 1)
"""
FACTORIAL_SIZEOF_ERROR = [
    "line 13:2: omega could not prove the goal:\n"
    "where\n a := n\n b := ↑(sizeOf (n - 1))\n c := ↑(sizeOf n)"
]
BINARY_DEFINITION = """def binary_search (xs : List Int) (target : Int) : Int :=
  match xs with
  | [] => -1
  | py_head_1 :: py_tail_2 => binary_search (xs.drop 1) target
"""
BINARY_CONTEXT_ERRORS = [
    "line 26:14: Tactic `contradiction` failed\n"
    "target : ℤ\nxs : List ℤ\npy_head_1 : ℤ\npy_tail_2 : List ℤ\n"
    "⊢ [] = py_head_1 :: py_tail_2",
    "line 27:18: Tactic `rfl` failed: The left-hand side\n"
    "  head✝ :: tail✝\nis not definitionally equal to the right-hand side\n"
    "  py_head_1 :: py_tail_2\n"
    "target : ℤ\nxs : List ℤ\npy_head_1 : ℤ\npy_tail_2 : List ℤ",
    "line 29:55: Unknown constant `List.length_pos`",
    "line 31:76: Unknown constant `List.length_drop_le`",
    "line 32:158: Type mismatch\n"
    "  List.length_take_le ?m.223 ?m.224\nhas type\n"
    "  (List.take ?m.223 ?m.224).length ≤ ?m.223\n"
    "but is expected to have type\n"
    "  (List.take k (List.drop j xs)).length ≤ (List.drop j xs).length",
    "line 42:4: `simp` made no progress",
]


class MeasureParsingTests(unittest.TestCase):
    def test_extract_simple_measure(self):
        self.assertEqual(
            adaptive.extract_termination_measure(
                "termination_by xs.length\ndecreasing_by\n  omega"
            ),
            "xs.length",
        )

    def test_extract_measure_from_fenced_block(self):
        self.assertEqual(
            adaptive.extract_termination_measure(
                "```lean\ntermination_by n.natAbs\ndecreasing_by\n  omega\n```"
            ),
            "n.natAbs",
        )

    def test_measure_fingerprint_normalizes_whitespace_only(self):
        self.assertEqual(
            adaptive.measure_fingerprint("xs.length"),
            adaptive.measure_fingerprint("  xs.length  "),
        )
        self.assertNotEqual(
            adaptive.measure_fingerprint("xs.length"),
            adaptive.measure_fingerprint("xs"),
        )

    def test_response_history_records_measure(self):
        record = adaptive.record_response(
            "```lean\ntermination_by n\ndecreasing_by\n  omega\n```",
            "termination_by n\ndecreasing_by\n  omega",
            attempt=1, phase="termination", action="whole_termination",
            errors_before=FACTORIAL_SIZEOF_ERROR,
        )
        self.assertEqual(record["termination_measure"], "n")
        self.assertTrue(record["termination_measure_fingerprint"])

    def test_measure_history_observations_require_lean_checked_failure(self):
        history = [
            {
                "phase": "termination", "attempt": 1,
                "termination_measure": "n",
                "lean_checked": False, "lean_verdict": None,
                "progress_status": "not_checked",
            },
            {
                "phase": "termination", "attempt": 2,
                "termination_measure": "n",
                "lean_checked": True, "lean_verdict": "failed",
                "progress_status": "changed_diagnostics",
            },
        ]
        observations = adaptive.measure_history_observations("n", history)
        self.assertEqual(len(observations), 1)
        self.assertEqual(observations[0]["attempt"], 2)


class AdaptiveTerminationTests(unittest.TestCase):
    def test_scalar_sizeof_obligation_disables_frozen_measure_local_repair(self):
        previous = "termination_by n\ndecreasing_by\n  simp_wf\n  omega"
        evidence = adaptive.measure_reconsideration_evidence(
            FACTORIAL_DEFINITION, previous, FACTORIAL_SIZEOF_ERROR
        )
        self.assertTrue(evidence["triggered"])
        self.assertEqual(evidence["measure"], "n")
        self.assertEqual(evidence["measure_type"], "Int")
        self.assertFalse(adaptive.should_localize_termination(
            2, 3, FACTORIAL_DEFINITION, previous, FACTORIAL_SIZEOF_ERROR, []
        ))

    def test_list_length_measure_can_still_use_local_body_repair(self):
        previous = "termination_by xs.length\ndecreasing_by\n  simp_wf\n  omega"
        errors = ["line 20:4: omega could not prove the goal:\n"
                  "⊢ (List.take k (List.drop j xs)).length < xs.length"]
        self.assertFalse(adaptive.measure_reconsideration_evidence(
            BINARY_DEFINITION, previous, errors
        )["triggered"])
        self.assertTrue(adaptive.should_localize_termination(
            2, 3, BINARY_DEFINITION, previous, errors, []
        ))

    def test_final_termination_budget_slot_is_whole_proof(self):
        self.assertFalse(adaptive.should_localize_termination(
            3, 3, BINARY_DEFINITION,
            "termination_by xs.length\ndecreasing_by\n  omega",
            ["line 20:4: omega could not prove the goal"],
            [],
        ))

    def test_measure_history_is_included_in_termination_feedback(self):
        history = [{
            "phase": "termination", "attempt": 1,
            "action": "whole_termination",
            "termination_measure": "n",
            "lean_checked": True, "lean_verdict": "failed",
            "progress_status": "changed_diagnostics",
        }]
        prompt = adaptive.termination_feedback(
            FACTORIAL_DEFINITION, FACTORIAL_SIZEOF_ERROR,
            "termination_by n\ndecreasing_by\n  omega", history
        )
        self.assertIn("TERMINATION-MEASURE HISTORY", prompt)
        self.assertIn("same normalized measure expression", prompt)
        self.assertIn("`n`", prompt)

    def test_strategy_record_stores_measure(self):
        record = adaptive.strategy_record(
            "termination_by xs.length\ndecreasing_by\n  omega",
            attempt=1, phase="termination", action="whole_termination",
            verdict="lean_failed",
            errors=["line 20:4: omega could not prove the goal"],
            errors_before=["line 1:1: termination failed"],
        )
        self.assertEqual(record["termination_measure"], "xs.length")


class CompilerContextFeedbackTests(unittest.TestCase):
    def test_context_feedback_identifies_unavailable_names(self):
        audit = diagnostics.analyze_termination_context(
            BINARY_DEFINITION, "", BINARY_CONTEXT_ERRORS
        )
        names = [x["message"] for x in audit["issues"] if x["kind"] == "name_unavailable"]
        self.assertTrue(any("List.length_pos" in x for x in names))
        self.assertTrue(any("List.length_drop_le" in x for x in names))

    def test_context_feedback_identifies_failed_context_assumptions(self):
        proof = """decreasing_by
  have h1 : xs = py_head_1 :: py_tail_2 := by
    rfl
  contradiction
"""
        audit = diagnostics.analyze_termination_context(
            BINARY_DEFINITION, proof, BINARY_CONTEXT_ERRORS
        )
        kinds = {x["kind"] for x in audit["issues"]}
        self.assertIn("contradiction_not_established", kinds)
        self.assertIn("not_definitionally_equal", kinds)
        self.assertIn("application_or_type_mismatch", kinds)
        self.assertIn("unverified_pattern_variable_relation", kinds)
        self.assertIn("simplifier_no_progress", kinds)

    def test_context_feedback_is_not_a_proof_or_tactic_template(self):
        audit = diagnostics.analyze_termination_context(
            BINARY_DEFINITION, "", BINARY_CONTEXT_ERRORS
        )
        text = diagnostics.format_termination_context_feedback(audit)
        self.assertIn("NOT proof steps", text)
        self.assertIn("Do not invent relationships", text)
        self.assertNotIn("by\n", text)


class RunnerCompatibilityTests(unittest.TestCase):
    def test_stage_version_and_run_folder(self):
        self.assertEqual(runner.STAGE3311_VERSION, "3.3.11")
        self.assertTrue(runner.RUN_BASE.name.endswith("stage3_3_11"))

    def test_original_cases_budgets_and_fixtures_are_unchanged(self):
        self.assertEqual(runner.CASES, runner3310.CASES)
        self.assertEqual(runner.FIXTURE_SHA256, runner3310.FIXTURE_SHA256)
        self.assertEqual(runner.MAX_TERMINATION_OPUS_CALLS, runner3310.MAX_TERMINATION_OPUS_CALLS)
        self.assertEqual(runner.MAX_CORRECTNESS_OPUS_CALLS, runner3310.MAX_CORRECTNESS_OPUS_CALLS)
        self.assertEqual(runner.MAX_TOTAL_OPUS_CALLS, runner3310.MAX_TOTAL_OPUS_CALLS)

    def test_runner_uses_stage3311_controller_and_measure_gate(self):
        source = inspect.getsource(runner)
        self.assertIn("from stage3311_controller import", source)
        self.assertIn("should_localize_termination", source)
        self.assertIn("termination_measure_metrics", source)
        self.assertIn("stage3311_termination_context_", source)
        self.assertIn("opus_only_five_stage3_3_11", source)

    def test_manifest_records_new_features(self):
        source = inspect.getsource(runner.request_config)
        self.assertIn("'termination_measure_history': True", source)
        self.assertIn("'measure_reconsideration_gate': True", source)
        self.assertIn("'compiler_context_specific_feedback': True", source)
        self.assertIn("'measure_reconsideration_gate_events': True", source)


if __name__ == "__main__":
    unittest.main(verbosity=2)
