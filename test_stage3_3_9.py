"""Stage 3.3.9 offline regression tests.

All Lean output below is synthetic fixture data. These tests validate parsing,
controller decisions and structural editing only; they do not claim a Lean proof.
"""
from __future__ import annotations

import hashlib
import unittest

import stage339_goal_feedback as gf
import stage339_error_feedback as ef
import stage339_integrity as integrity
import stage339_controller as controller
import run_original_five_stage3_3_9 as runner
import run_original_five_stage3_3_8 as runner338
from stage31_localized_repair import Site


FACTORIAL_DEF = (
    "def factorial (n : Int) : Int := "
    "if n <= 1 then 1 else n * factorial (n - 1)"
)
MAXIMUM_DEF = """def maximum_acc (xs : List Int) (current : Int) : Int :=
  match xs with
  | [] => current
  | head :: tail => maximum_acc tail head"""


def make_site(proof: str, start: int, stop: int, kind="branch") -> Site:
    lines = proof.rstrip().splitlines()
    before = "\n".join(lines[:start])
    after = "\n".join(lines[stop:])
    original = "\n".join(lines[start:stop])
    return Site(
        kind=kind, start=start, stop=stop, start_line=20 + start,
        indent=lines[start][:len(lines[start])-len(lines[start].lstrip(" \\t"))],
        original=original, error_kind="unsolved_goals",
        error_message="fixture Lean diagnostic", reported_goal=None,
        reported_hypotheses=(), reported_case=None,
        preceding_sha256=hashlib.sha256(before.encode()).hexdigest(),
        following_sha256=hashlib.sha256(after.encode()).hexdigest(),
    )


class InductionAlignmentTests(unittest.TestCase):
    def test_flags_quantified_binder_absent_from_recursive_call(self):
        hypotheses = [{
            "name": "ih",
            "type": "∀ (m : Nat), factorial n = Int.ofNat (Nat.factorial m)",
        }]
        facts = gf.induction_alignment_audit(hypotheses, FACTORIAL_DEF)
        self.assertEqual(len(facts), 1)
        self.assertIn("textual heuristic only", facts[0])
        self.assertIn("quantifies `m`", facts[0])

    def test_does_not_flag_accumulator_present_in_recursive_call(self):
        hypotheses = [{
            "name": "ih",
            "type": "∀ (current : Int), maximum_acc tail current = List.foldl f current tail",
        }]
        self.assertEqual(gf.induction_alignment_audit(hypotheses, MAXIMUM_DEF), [])

    def test_no_function_name_means_no_alignment_guess(self):
        self.assertEqual(gf.induction_alignment_audit(
            [{"name": "ih", "type": "∀ n, f n = n"}], "theorem t : True := by trivial"), [])

    def test_fold_goal_classification(self):
        self.assertEqual(
            gf.classify_goal_shape(
                "List.foldl f head tail = List.foldl f current tail", MAXIMUM_DEF),
            "list_fold_equality",
        )


class CompilerFailureClassificationTests(unittest.TestCase):
    def test_rewrite_failure_is_classified(self):
        labels = ef.classify_compiler_failure([
            "line 12:4: tactic 'rewrite' failed, did not find an occurrence"
        ])
        self.assertIn("rewrite_target_not_found", labels)

    def test_heartbeat_is_classified(self):
        labels = ef.classify_compiler_failure([
            "maximum number of heartbeats (200000) has been reached"
        ])
        self.assertIn("simplification_or_tactic_timeout", labels)

    def test_fold_goal_with_omega_is_not_called_plain_arithmetic(self):
        labels = ef.classify_compiler_failure([
            "omega could not prove the goal: List.foldl f xs = List.foldl f ys"
        ])
        self.assertIn("arithmetic_tactic_on_structural_fold_goal", labels)
        self.assertNotIn("arithmetic_goal_unresolved", labels)

    def test_termination_is_classified(self):
        labels = ef.classify_compiler_failure([
            "failed to prove termination, possible solutions"
        ])
        self.assertIn("termination_obligation", labels)


class ControllerTests(unittest.TestCase):
    def test_repair_audit_reports_induction_mismatch(self):
        errors = [
            "line 20:1: unsolved goals\nn : Int\n"
            "ih : ∀ (m : Nat), factorial n = Int.ofNat (Nat.factorial m)\n"
            "⊢ factorial (n - 1) = Int.ofNat (Nat.factorial 0)"
        ]
        audit = controller.repair_diagnostics(FACTORIAL_DEF, errors)
        self.assertTrue(audit["induction_alignment_warnings"])
        self.assertTrue(audit["evidence_only"])

    def test_induction_mismatch_escalates_to_whole_proof(self):
        errors = [
            "line 20:1: unsolved goals\nn : Int\n"
            "ih : ∀ (m : Nat), factorial n = Int.ofNat (Nat.factorial m)\n"
            "⊢ factorial (n - 1) = Int.ofNat (Nat.factorial 0)"
        ]
        action, site, reason = controller.choose_correctness_repair(
            2, 4, "by\n  simp", FACTORIAL_DEF, "theorem t : True",
            errors, set(), last_action="whole",
        )
        self.assertEqual(action, "whole")
        self.assertIsNone(site)
        self.assertIn("induction-hypothesis", reason)

    def test_repeated_normalized_proof_is_detected(self):
        proof = "by\n  induction xs with\n  | nil => rfl"
        history = [controller.strategy_record(
            proof, attempt=1, phase="correctness", action="whole",
            verdict="lean_failed", errors=["unsolved goals"])]
        self.assertTrue(controller.is_repeated_strategy(
            "by   induction xs with | nil => rfl", history))

    def test_different_proof_is_not_marked_repeated(self):
        history = [controller.strategy_record(
            "by rfl", attempt=1, phase="correctness", action="whole",
            verdict="lean_failed", errors=["unsolved goals"])]
        self.assertFalse(controller.is_repeated_strategy("by omega", history))

    def test_tactic_signature_reads_inline_case_tactics(self):
        signature = controller.tactic_signature(
            "by\n  induction xs with\n  | nil => rfl\n  | cons x xs ih => simp")
        self.assertEqual(signature, ["induction", "rfl", "simp"])

    def test_feedback_contains_history_but_no_proof_steps(self):
        history = [controller.strategy_record(
            "by\n  simp", attempt=1, phase="correctness", action="whole",
            verdict="lean_failed", errors=["maximum number of heartbeats reached"])]
        prompt = controller.append_repair_strategy_feedback(
            "base prompt", FACTORIAL_DEF, "by\n  simp",
            ["maximum number of heartbeats reached"], history)
        self.assertIn("STAGE 3.3.9 PROOF-STATE-AWARE REPAIR AUDIT", prompt)
        self.assertIn("Avoid repeating", prompt)
        self.assertIn("simp", prompt)

    def test_termination_feedback_does_not_fabricate_goal(self):
        prompt = controller.termination_feedback(
            "def f (xs : List Int) := f xs.tail",
            ["failed to prove termination"])
        self.assertIn("termination diagnostic audit", prompt.lower())
        self.assertNotIn("⊢ sizeOf xs.tail < sizeOf xs", prompt)


class StructuralBranchIntegrityTests(unittest.TestCase):
    def test_exact_echoed_header_and_nested_split_branch_are_accepted(self):
        proof = "by\n  · next h =>\n    simp"
        site = make_site(proof, 1, 3)
        raw = """```lean
  · next h =>
    simp
      · omega
```"""
        candidate, reason, normalized = integrity.apply_structural_fragment(
            proof, site, raw)
        self.assertIsNotNone(candidate, reason)
        self.assertTrue(normalized)
        self.assertEqual(candidate.splitlines()[1], "  · next h =>")
        self.assertIn("      · omega", candidate)

    def test_same_level_sibling_branch_is_rejected(self):
        proof = "by\n  · next h =>\n    simp"
        site = make_site(proof, 1, 3)
        raw = """```lean
    simp
  · next sibling =>
    omega
```"""
        candidate, reason, _ = integrity.apply_structural_fragment(proof, site, raw)
        self.assertIsNone(candidate)
        self.assertIn("sibling-level", reason)

    def test_tactic_bullet_can_contain_nested_branch(self):
        proof = "by\n  · simp"
        site = make_site(proof, 1, 2, kind="tactic_line")
        raw = """```lean
simp
  · left =>
    omega
  · right =>
    omega
```"""
        candidate, reason, normalized = integrity.apply_structural_fragment(
            proof, site, raw)
        self.assertIsNotNone(candidate, reason)
        self.assertTrue(normalized)
        self.assertIn("      · left =>", candidate)
        self.assertIn("      · right =>", candidate)

    def test_unmodified_prefix_and_suffix_remain_frozen(self):
        proof = "by\n  have h : True := by trivial\n  · next h0 =>\n    simp\n  · next h1 =>\n    simp"
        site = make_site(proof, 2, 4)
        raw = """```lean
      omega
```"""
        candidate, reason, _ = integrity.apply_structural_fragment(
            proof, site, raw)
        self.assertIsNotNone(candidate, reason)
        self.assertEqual(candidate.splitlines()[1], proof.splitlines()[1])
        self.assertEqual(candidate.splitlines()[-2:], proof.splitlines()[-2:])



class MultiGoalFeedbackTests(unittest.TestCase):
    SAME_CASE_STATES = """case pos
head : Int
tail : List Int
ih : ∀ (current : Int), maximum_acc tail current = List.foldl f current tail
current : Int
⊢ maximum_acc tail head = List.foldl f (max current head) tail

case pos
head : Int
tail : List Int
ih : ∀ (current : Int), maximum_acc tail current = List.foldl f current tail
current : Int
⊢ List.foldl f head tail = List.foldl f current tail"""

    def test_new_error_feedback_keeps_distinct_goals_with_same_case(self):
        issue = {
            "line": 25, "kind": "unsolved_goals", "case": "pos",
            "compiler_goal": "⊢ List.foldl f head tail = List.foldl f current tail",
            "message": "fixture compiler message",
        }
        records = ef.make_probe_records(0, issue, self.SAME_CASE_STATES, MAXIMUM_DEF)
        self.assertEqual(len(records), 2)
        self.assertEqual([record["probe_case"] for record in records], ["pos", "pos"])
        self.assertNotEqual(records[0]["state_identity"], records[1]["state_identity"])

    def test_new_feedback_labels_fold_shape(self):
        audit = gf.analyze_goal_states(self.SAME_CASE_STATES, MAXIMUM_DEF)
        self.assertEqual(len(audit), 2)
        self.assertEqual([item["goal_shape"] for item in audit],
                         ["recursive_function_equality", "list_fold_equality"])

    def test_prompt_labels_evidence_as_diagnostic_only(self):
        issue = {
            "line": 25, "kind": "unsolved_goals", "case": "pos",
            "compiler_goal": "⊢ List.foldl f head tail = List.foldl f current tail",
            "message": "fixture compiler message",
        }
        records = ef.make_probe_records(0, issue, self.SAME_CASE_STATES, MAXIMUM_DEF)
        prompt = ef.format_prompt_evidence([issue], records)
        self.assertIn("STAGE 3.3.9 ERROR-ALIGNED", prompt)
        self.assertIn("multiple distinct retained goals", prompt)
        self.assertIn("NOT a proof", prompt)


class RunnerConfigurationTests(unittest.TestCase):
    def test_stage_version_and_run_folder(self):
        self.assertEqual(runner.STAGE339_VERSION, "3.3.9")
        self.assertTrue(runner.RUN_BASE.name.endswith("stage3_3_9"))

    def test_original_benchmark_and_budgets_unchanged(self):
        self.assertEqual(runner.CASES, (
            "factorial", "reverse_acc", "maximum_acc", "stack_push_pop", "binary_search"))
        self.assertEqual(runner.MAX_TERMINATION_OPUS_CALLS, 3)
        self.assertEqual(runner.MAX_CORRECTNESS_OPUS_CALLS, 4)
        self.assertEqual(runner.MAX_TOTAL_OPUS_CALLS, 35)

    def test_original_fixture_hashes_match_stage338(self):
        self.assertEqual(runner.FIXTURE_SHA256, runner338.FIXTURE_SHA256)

    def test_runner_uses_new_integrity_and_error_feedback_modules(self):
        import inspect
        source = inspect.getsource(runner)
        self.assertIn("from stage339_integrity import apply_structural_fragment", source)
        self.assertIn("from stage339_error_feedback import", source)
        self.assertIn("append_repair_strategy_feedback", source)


if __name__ == "__main__":
    unittest.main(verbosity=2)
