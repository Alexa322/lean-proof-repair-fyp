# FYP Stage 3.3.6 — Proof-State Feedback Upgrade

Stage 3.3.6 is an additive upgrade on top of the installed Stage 3.3.5 parser files.
It keeps the original five Python fixtures, theorem statements, Opus-only proof
authorship, and existing request budgets unchanged.

## What changes

1. **Localized repairs receive a state-application audit.** After the existing
   diagnostic-only Lean `trace_state` probe, the runner mechanically summarizes
   facts visible in that exact state. For example, it can report that the current
   target has no visible occurrence of the recursive function even though an
   induction hypothesis mentions it, that a hypothesis is a negated comparison,
   or that the goal is an equality between fold expressions.
2. **Whole-proof retries receive the same treatment.** Previously, the final
   whole-proof request received compiler diagnostics but no fresh tactic-state
   snapshot. Stage 3.3.6 probes the latest Lean-checked candidate before sending
   that prompt, when a real positioned error line and an instrumentable tactic
   are available.
3. **Evidence is auditable.** Each successful audit is saved as
   `*_state_feedback.json`; the original Lean state remains in the existing
   `*_goal_evidence.json` file. Summary counters separate localized and
   whole-proof probes.
4. **No proof recipe is injected.** The audit does not provide tactics, named
   lemmas, or a theorem-specific proof. Opus still authors the proof text, and
   the normal Lean checker plus independent final check remain authoritative.

If Lean does not print a usable state, the runner sends the existing prompt
without fabricated hypotheses or goals.

## Requirements

Install Stage 3.3.5 and its prior-stage dependencies first. In particular, the
parser directory must already contain `stage335_integrity.py`,
`stage334_progress.py`, `stage334_cleanup.py`, `stage33_evidence.py`,
`stage32_transport.py`, and the existing Stage 2/3 support modules.

## Install

From the existing `parser/` directory, with the virtual environment already
active:

```bash
unzip -o ~/Downloads/fyp_stage3_3_6_proof_state_feedback.zip
```

No `cd`, environment activation, dependency reinstall, or overwrite of
`MyProject/check.lean` is required. Publishing the combined project check
remains opt-in and is off by default.

## Tests

Focused tests:

```bash
python -m unittest -v test_stage3_3_6
```

Regression tests (run only if the corresponding earlier-stage files are
installed):

```bash
python -m unittest -v test_stage3_3_6 test_stage3_3_5 test_stage3_3_4 test_stage3_3_2 test_stage3_3_1 test_stage3_3 test_stage3_2 test_stage3_1 test_stage2_1 test_stage2_1_python_shape test_reliability_upgrade
```

The isolated validation run passed 164 tests across Stage 3.3.6 and the
available Stage 3.3.5, 3.3.2, 3.3.1, 3.3, 3.2, 3.1, Stage 2.1 and reliability
modules. An additional 21 Stage 3.3.4 tests passed; one Stage 3.3.4 metadata
test was not run in the isolated build because its optional
`run_original_five_stage3_3_3.py` dependency was not present there. No live
Opus/Lean theorem proof was run in the packaging environment.

## First live experiment

Run only the previously problematic algorithm first:

```bash
python run_original_five_stage3_3_6.py --case maximum_acc
```

Inspect:

- `full_console_transcript.txt`
- `case_runs/maximum_acc/correctness_whole_attempt_04_goal_evidence.json`
- `case_runs/maximum_acc/correctness_whole_attempt_04_state_feedback.json`
- `case_runs/maximum_acc/correctness_local_attempt_*_state_feedback.json`
- `case_runs/maximum_acc/controller_events.json`
- `case_runs/maximum_acc/case_report.json`
- `summary.json`

The exact whole-proof probe filename may differ if a different attempt is the
first whole-proof retry with a positioned Lean error.

The key check is whether the final Opus prompt contains both the real Lean
state and the mechanically derived state-application audit. The audit itself
is not a proof and does not count as a verified branch.

## Full benchmark

Only after reviewing the focused `maximum_acc` result:

```bash
python run_original_five_stage3_3_6.py
python compare_stage3_3_6_results.py
```

The comparator excludes focused runs and incomplete five-case runs. Stage
3.3.5 and Stage 3.3.6 are optional until completed full-five summaries exist.

## Preserved research controls

- Original five algorithms and fixture hashes.
- Original theorem statements.
- Opus-only mathematical proof authorship; no generic proof templates, schemas,
  engineered theorem-specific proof scripts, or proof cache.
- Three termination attempts per case, four correctness attempts per case,
  and 35 global logical Opus requests.
- Structural cleanup remains separate from Opus-authored tactics.
- Every theorem success requires the normal Lean check and independent final
  Lean recheck.
- Lean theorem verification is not a formal proof of Python-to-Lean semantic
  equivalence; the existing semantic audit and differential-test limitations
  remain in force.
