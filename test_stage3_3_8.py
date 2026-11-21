"""Stage 3.3.8 offline regressions for multi-goal evidence and branch integrity.

The multi-goal strings below are parser fixtures for unit tests only. They are
not represented as output from the benchmark's live Lean run.
"""
from __future__ import annotations

import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import stage338_goal_feedback as gf
import stage338_error_feedback as fb
import stage338_evidence as ev
import stage338_have_probe as hp
import stage338_integrity as integrity
import run_original_five_stage3_3_8 as runner
from stage31_localized_repair import Site, proof_start_line


DEF = """def maximum_acc (xs : List Int) (current : Int) : Int :=
  match xs with
  | [] => current
  | head :: tail => maximum_acc tail head"""

MULTI_GOAL_SAME_CASE = """case pos
head : ℤ
tail : List ℤ
ih : ∀ (current : ℤ), maximum_acc tail current = List.foldl (fun m x => max m x) current tail
current : ℤ
h✝ : current < head
⊢ maximum_acc tail head = List.foldl (fun m x => max m x) (max current head) tail

case pos
head : ℤ
tail : List ℤ
ih : ∀ (current : ℤ), maximum_acc tail current = List.foldl (fun m x => max m x) current tail
current : ℤ
h : current < head
⊢ List.foldl (fun m x => max m x) head tail = List.foldl (fun m x => max m x) current tail"""

MULTI_GOAL_DIFFERENT_CASES = """case pos
n : Nat
⊢ n = n

case neg
n : Nat
h : n > 0
⊢ n = 0"""


def _site(proof: str, start: int, stop: int, kind="branch") -> Site:
    lines = proof.rstrip().splitlines()
    before = "\n".join(lines[:start])
    after = "\n".join(lines[stop:])
    original = "\n".join(lines[start:stop])
    return Site(
        kind=kind, start=start, stop=stop, start_line=10 + start,
        indent=lines[start][:len(lines[start])-len(lines[start].lstrip(" \t"))],
        original=original, error_kind="unsolved_goals",
        error_message="fixture diagnostic", reported_goal=None,
        reported_hypotheses=(), reported_case=None,
        preceding_sha256=hashlib.sha256(before.encode()).hexdigest(),
        following_sha256=hashlib.sha256(after.encode()).hexdigest(),
    )


class MultiGoalParsingTests(unittest.TestCase):
    def test_two_distinct_goals_with_same_case_are_both_retained(self):
        states = gf.parse_goal_states(MULTI_GOAL_SAME_CASE)
        self.assertEqual(len(states), 2)
        self.assertEqual([x["case"] for x in states], ["pos", "pos"])
        self.assertNotEqual(states[0]["goal"], states[1]["goal"])
        self.assertNotEqual(states[0]["state_fingerprint"], states[1]["state_fingerprint"])

    def test_all_cases_and_hypotheses_are_preserved(self):
        states = gf.parse_goal_states(MULTI_GOAL_DIFFERENT_CASES)
        self.assertEqual([x["case"] for x in states], ["pos", "neg"])
        h = next(item for item in states[1]["hypotheses"] if item["name"] == "h")
        self.assertEqual(h["type"], "n > 0")

    def test_display_only_hypothesis_name_is_parsed_as_evidence(self):
        state = gf.parse_goal_states(MULTI_GOAL_SAME_CASE)[0]
        names = [x["name"] for x in state["hypotheses"]]
        self.assertIn("h✝", names)
        # Parsing a displayed name does not turn it into a tactic recommendation.

    def test_goal_line_wrapping_does_not_change_state_identity(self):
        first = """case pos
n : Nat
⊢ Nat.succ n = Nat.succ n"""
        second = """case pos
n : Nat
⊢ Nat.succ n =
  Nat.succ n"""
        a = gf.parse_goal_states(first)[0]
        b = gf.parse_goal_states(second)[0]
        self.assertEqual(a["state_fingerprint"], b["state_fingerprint"])

    def test_no_state_is_fabricated_when_turnstile_is_absent(self):
        self.assertEqual(gf.parse_goal_states("case pos\nn : Nat"), [])
        self.assertEqual(gf.analyze_goal_state("no state", DEF)["status"],
                         "no_complete_lean_state")


class MultiGoalFeedbackTests(unittest.TestCase):
    def test_probe_records_keep_same_case_goals_separate(self):
        issue = {
            "kind": "unsolved_goals", "line": 20, "column": 2,
            "case": None, "compiler_goal": None, "message": "unsolved goals",
        }
        records = fb.make_probe_records(0, issue, MULTI_GOAL_SAME_CASE, DEF)
        self.assertEqual(len(records), 2)
        self.assertEqual(records[0]["probe_case"], records[1]["probe_case"])
        self.assertNotEqual(records[0]["state_identity"], records[1]["state_identity"])

    def test_fold_accumulator_observations_are_state_local(self):
        issue = {
            "kind": "unsolved_goals", "line": 20, "column": 2,
            "case": None, "compiler_goal": None, "message": "unsolved goals",
        }
        records = fb.make_probe_records(0, issue, MULTI_GOAL_SAME_CASE, DEF)
        combined = "\n".join(fact for record in records for fact in record["facts"])
        self.assertIn("Visible `List.foldl` accumulator syntax differs", combined)
        self.assertIn("`current`", combined)
        self.assertIn("`(max current head)`", combined)
        self.assertIn("textual comparison only", combined)

    def test_identical_state_is_deduplicated_independent_of_source_line(self):
        issue_a = {"kind": "unsolved_goals", "line": 20, "message": "a"}
        issue_b = {"kind": "type_mismatch", "line": 24, "message": "b"}
        a = fb.make_probe_records(0, issue_a, MULTI_GOAL_DIFFERENT_CASES, DEF)
        b = fb.make_probe_records(1, issue_b, MULTI_GOAL_DIFFERENT_CASES, DEF)
        self.assertEqual(
            [fb.probe_state_identity(x) for x in a],
            [fb.probe_state_identity(x) for x in b],
        )

    def test_prompt_explicitly_marks_same_case_multiple_goals(self):
        issue = {"kind": "unsolved_goals", "line": 20, "column": 2,
                 "case": None, "compiler_goal": None, "message": "unsolved goals"}
        records = fb.make_probe_records(0, issue, MULTI_GOAL_SAME_CASE, DEF)
        prompt = fb.format_prompt_evidence([issue], records)
        self.assertIn("Case labels are not unique goal identifiers", prompt)
        self.assertIn("multiple distinct retained goals", prompt)
        self.assertEqual(prompt.count("Verbatim Lean trace_state BEFORE tactic"), 2)


    def test_probe_issue_order_deduplicates_source_line_not_compiler_records(self):
        issues = [
            {"kind": "unsolved_goals", "line": 20, "message": "first"},
            {"kind": "type_mismatch", "line": 20, "message": "second at same line"},
            {"kind": "simp_no_progress", "line": 24, "message": "third"},
        ]
        selected = fb.ordered_probe_issues(issues)
        self.assertEqual([item["line"] for _, item in selected], [20, 24])
        self.assertEqual(len(issues), 3)  # caller retains all compiler issues


class ProbeRetentionTests(unittest.TestCase):
    DEF = "def f (n : Nat) : Nat := n"
    THM = "theorem f_ok (n : Nat) : f n = n"
    PROOF = "by\n  have h : n = n := by rfl\n  exact h"

    def test_correctness_probe_retains_more_than_two_state_messages(self):
        start = proof_start_line(self.DEF, self.THM)
        line = start + 2  # standalone `exact h`
        messages = [
            {"severity": "information", "data": f"case c{i}\nn : Nat\n⊢ n = n"}
            for i in range(5)
        ]
        with tempfile.TemporaryDirectory() as directory:
            with patch.object(ev, "_execute", return_value={
                "exit_code": 1, "messages": messages
            }) as execute:
                raw = ev.correctness_goal_probe(
                    SimpleNamespace(), self.DEF, self.THM, self.PROOF,
                    line, Path(directory), "multi"
                )
            self.assertEqual(raw.count("⊢"), 5)
            evidence = json.loads((Path(directory) / "multi_goal_evidence.json").read_text())
            self.assertEqual(evidence["reported_state_count"], 5)
            self.assertEqual(evidence["returned_state_count"], 5)
            execute.assert_called_once()

    def test_have_probe_retains_all_returned_states_and_cache(self):
        start = proof_start_line(self.DEF, self.THM)
        line = start + 1  # standalone `have`
        messages = [
            {"severity": "information", "data": f"case h{i}\nn : Nat\n⊢ n = n"}
            for i in range(4)
        ]
        with tempfile.TemporaryDirectory() as directory:
            with patch.object(hp, "_execute", return_value={
                "exit_code": 1, "messages": messages
            }) as execute:
                first = hp.probe_have_line(
                    SimpleNamespace(), self.DEF, self.THM, self.PROOF,
                    line, Path(directory), "have_multi"
                )
                second = hp.probe_have_line(
                    SimpleNamespace(), self.DEF, self.THM, self.PROOF,
                    line, Path(directory), "have_multi"
                )
            self.assertEqual(first.count("⊢"), 4)
            self.assertEqual(second, first)
            execute.assert_called_once()
            evidence = json.loads(
                (Path(directory) / "have_multi_goal_evidence.json").read_text()
            )
            self.assertEqual(evidence["reported_state_count"], 4)
            self.assertEqual(evidence["insertion_kind"], "before_standalone_have")


class BranchHeaderIntegrityTests(unittest.TestCase):
    def setUp(self):
        self.proof = (
            "by\n"
            "  · next h =>\n"
            "    simp\n"
            "  · next g =>\n"
            "    simp\n"
        )
        self.site = _site(self.proof, 1, 3)

    def test_exact_echoed_next_header_is_removed_and_preserved_once(self):
        candidate, reason, applied = integrity.apply_structural_fragment(
            self.proof, self.site, "· next h =>\n  simp [h]"
        )
        self.assertTrue(applied, reason)
        self.assertEqual(candidate.splitlines().count("  · next h =>"), 1)
        self.assertIn("  · next h =>\n    simp [h]", candidate)

    def test_changed_branch_header_is_rejected(self):
        candidate, reason, applied = integrity.apply_structural_fragment(
            self.proof, self.site, "· next g =>\n  simp [h]"
        )
        self.assertFalse(applied)
        self.assertIsNone(candidate)
        self.assertIn("changed the selected branch/case header", reason)

    def test_sibling_header_inside_body_is_rejected(self):
        candidate, reason, applied = integrity.apply_structural_fragment(
            self.proof, self.site, "simp [h]\n· next g =>\n  simp"
        )
        self.assertFalse(applied)
        self.assertIsNone(candidate)
        self.assertIn("additional branch/case header", reason)

    def test_case_header_without_space_after_pipe_is_rejected_inside_body(self):
        proof = "by\n  | case pos =>\n    simp\n"
        site = _site(proof, 1, 3)
        candidate, reason, applied = integrity.apply_structural_fragment(
            proof, site, "simp\n|case neg =>\n  simp"
        )
        self.assertFalse(applied)
        self.assertIsNone(candidate)
        self.assertIn("additional branch/case header", reason)

    def test_case_header_echo_is_preserved_once(self):
        proof = "by\n  | case pos =>\n    simp\n"
        site = _site(proof, 1, 3)
        candidate, reason, applied = integrity.apply_structural_fragment(
            proof, site, "| case pos =>\n  simp [h]"
        )
        self.assertTrue(applied, reason)
        self.assertEqual(candidate.splitlines().count("  | case pos =>"), 1)


class RunnerIntegrationTests(unittest.TestCase):
    def _report(self):
        keys = (
            "error_aligned_probe_attempts", "goal_state_feedback_prompts",
            "error_aligned_feedback_prompts", "goal_state_feedback_facts",
            "error_aligned_probe_states", "max_distinct_cases_per_prompt",
            "max_distinct_states_per_prompt", "multi_branch_feedback_prompts",
            "multi_goal_feedback_prompts", "same_case_multi_goal_feedback_prompts",
            "localized_goal_state_probes", "whole_proof_goal_state_probes",
        )
        return {key: 0 for key in keys}

    def test_runner_retains_two_goals_under_same_case_label(self):
        issue = {"kind": "unsolved_goals", "line": 20, "column": 2,
                 "case": None, "compiler_goal": None, "message": "unsolved goals"}
        with tempfile.TemporaryDirectory() as directory:
            report = self._report()
            with patch.object(runner, "compiler_issues", return_value=[issue]), \
                 patch.object(runner, "ordered_probe_issues", return_value=[(0, issue)]), \
                 patch.object(runner, "correctness_goal_probe", return_value=MULTI_GOAL_SAME_CASE), \
                 patch.object(runner, "probe_have_line", return_value=None):
                prompt = runner._attach_correctness_goal_evidence(
                    "BASE", object(), DEF, "theorem t : True", "by\n  trivial",
                    ["unsolved goals"], Path(directory), "same_case", report
                )
            audit = json.loads((Path(directory) / "same_case_state_feedback.json").read_text())
            self.assertEqual(audit["distinct_state_count"], 2)
            self.assertTrue(audit["same_case_multi_goal"])
            self.assertEqual(audit["distinct_probed_cases"], ["pos"])
            self.assertEqual(report["multi_goal_feedback_prompts"], 1)
            self.assertEqual(report["same_case_multi_goal_feedback_prompts"], 1)
            self.assertEqual(report["multi_branch_feedback_prompts"], 0)
            self.assertEqual(report["error_aligned_probe_states"], 2)
            self.assertEqual(prompt.count("Verbatim Lean trace_state BEFORE tactic"), 2)

    def test_runner_caps_prompt_states_without_changing_probe_budget(self):
        raw = "\n\n".join(
            f"case pos\nn : Nat\n⊢ n = {i}" for i in range(6)
        )
        issue = {"kind": "unsolved_goals", "line": 20, "column": 2,
                 "case": None, "compiler_goal": None, "message": "unsolved goals"}
        with tempfile.TemporaryDirectory() as directory:
            report = self._report()
            with patch.object(runner, "compiler_issues", return_value=[issue]), \
                 patch.object(runner, "ordered_probe_issues", return_value=[(0, issue)]), \
                 patch.object(runner, "correctness_goal_probe", return_value=raw), \
                 patch.object(runner, "probe_have_line", return_value=None):
                runner._attach_correctness_goal_evidence(
                    "BASE", object(), DEF, "theorem t : True", "by\n  trivial",
                    ["unsolved goals"], Path(directory), "cap", report
                )
            audit = json.loads((Path(directory) / "cap_state_feedback.json").read_text())
            self.assertEqual(audit["distinct_state_count"], fb.MAX_DISTINCT_STATES)
            self.assertEqual(report["error_aligned_probe_attempts"], 1)
            self.assertEqual(report["max_distinct_states_per_prompt"], fb.MAX_DISTINCT_STATES)

    def test_runner_deduplicates_same_state_returned_for_two_error_lines(self):
        issue_a = {"kind": "unsolved_goals", "line": 20, "column": 2,
                   "case": None, "compiler_goal": None, "message": "a"}
        issue_b = {"kind": "type_mismatch", "line": 24, "column": 2,
                   "case": None, "compiler_goal": None, "message": "b"}
        with tempfile.TemporaryDirectory() as directory:
            report = self._report()
            with patch.object(runner, "compiler_issues", return_value=[issue_a, issue_b]), \
                 patch.object(runner, "ordered_probe_issues",
                              return_value=[(0, issue_a), (1, issue_b)]), \
                 patch.object(runner, "correctness_goal_probe",
                              return_value=MULTI_GOAL_DIFFERENT_CASES), \
                 patch.object(runner, "probe_have_line", return_value=None):
                runner._attach_correctness_goal_evidence(
                    "BASE", object(), DEF, "theorem t : True", "by\n  trivial",
                    ["a", "b"], Path(directory), "dedupe", report
                )
            audit = json.loads((Path(directory) / "dedupe_state_feedback.json").read_text())
            self.assertEqual(audit["distinct_state_count"], 2)
            self.assertEqual(len(audit["probe_attempts"]), 2)
            self.assertEqual(audit["probe_attempts"][1]["status"], "duplicate_goal_states")
            self.assertEqual(report["error_aligned_probe_states"], 2)


class ScientificGuardTests(unittest.TestCase):
    def test_stage_version_budgets_and_fixtures_are_unchanged(self):
        import run_original_five_stage3_3_7 as previous
        self.assertEqual(runner.STAGE338_VERSION, "3.3.8")
        self.assertEqual(runner.RUN_BASE.name, "opus_only_five_stage3_3_8")
        self.assertEqual(runner.CASES, previous.CASES)
        self.assertEqual(runner.FIXTURE_SHA256, previous.FIXTURE_SHA256)
        self.assertEqual(
            (runner.MAX_TERMINATION_OPUS_CALLS,
             runner.MAX_CORRECTNESS_OPUS_CALLS,
             runner.MAX_TOTAL_OPUS_CALLS),
            (3, 4, 35),
        )
        self.assertFalse(runner.PUBLISH_COMBINED_CHECK)

    def test_no_proof_tactics_or_theorem_specific_solution_is_added(self):
        source = Path(fb.__file__).read_text(encoding="utf-8")
        for forbidden in ("max_eq_left", "max_eq_right", "le_of_not_gt",
                          "sorry", "admit", "axiom"):
            self.assertNotIn(forbidden, source)
        self.assertNotIn("theorem maximum_acc_correct", source)


if __name__ == "__main__":
    unittest.main()
