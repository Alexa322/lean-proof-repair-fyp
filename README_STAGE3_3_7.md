# FYP Stage 3.3.7 — error-aligned, multi-branch Lean proof-state feedback

## Research purpose and restrictions

This additive update leaves the original five Python functions, their SHA256-frozen theorem statements, and the deterministic AST→Lean translation untouched. Claude Opus 5.5 authors every mathematical proof step; no generic or case-specific proof template, prewritten lemma, theorem weakening, proof cache, `sorry`, `admit`, `axiom`, `unsafe` or `partial` is introduced. Lean remains the sole authority on proof correctness. Limits remain **3 logical termination requests + 4 logical correctness requests per case, 35 global logical Opus requests**, with the existing within-run transport resume ledger and independent Lean final verification.

Stage 3.3.7 adds ONLY diagnostic text and extra temporary Lean probes. It does not modify the Lean code being checked or automatically insert proof tactics. Its source-derived feedback is a *textual shape analysis*, not an assertion that an induction hypothesis can or cannot be applied.

## Changes since 3.3.6

1. **Multiple error locations and cases.** Collect actual Lean diagnostic records, then attempt up to **four distinct positioned error-line probes** while retaining up to **two distinct Lean-printed case states** per Opus prompt. When one state is not available, the complete actual compiler issue (including type mismatch) is still preserved. No case is invented from a missing probe.
2. **Standalone `have` probe.** The old `trace_state` helper skipped a standalone `have` tactic. Stage 3.3.7 can insert `trace_state` *before* that line, into a disposable diagnostic-only file. It refuses unsupported syntax and checks saved probe-source hashes upon resume.
3. **Error-time versus pre-tactic provenance.** The controller records the compiler-reported goal (often the goal *after* tactics have run) distinctly from the `trace_state` goal (always the state *before* the probed tactic). If both are present and textually differ, the prompt explicitly warns that they represent different stages of execution.
4. **Conservative expression-shape comparison.** When a printed induction hypothesis and printed goal contain `List.foldl` with the same textual folding function/list, note if their printed accumulator terms differ. This is purely a string-level observation; quantified variables can be instantiated, and no equality, inequality, rewrite or proof is inferred.
5. **Research counters.** `error_aligned_probe_attempts`, `error_aligned_probe_states`, `error_aligned_feedback_prompts`, `multi_branch_feedback_prompts`, and `max_distinct_cases_per_prompt` are added to the case report and summary. **No probe is counted as a verified theorem.** The older `localized_goal_state_probes` / `whole_proof_goal_state_probes` now count actual retained states, not prompts.
6. **Regression fixtures.** `stage337_real_trace_fixtures.json` contains exact Lean diagnostics and printed `pos` states taken from the supplied Stage 3.3.6 run. Synthetic *test-only* `neg` state exercises multi-branch assembly without claiming Lean generated that state in the previous run.

## Files

- `run_original_five_stage3_3_7.py` — additive runner, unchanged proof budget/fixtures.
- `stage337_error_feedback.py` — structures compiler errors and juxtaposes real trace states.
- `stage337_have_probe.py` — safe temporary `trace_state` injection for standalone `have` tactics.
- `compare_stage3_3_7_results.py` — read-only full-five comparison, excludes focused cases and missing optional stages.
- `test_stage3_3_7.py` — 16 new offline tests (mocked Lean probe where needed).
- `stage337_real_trace_fixtures.json` — immutable reference evidence from uploaded JSON.
- `README_STAGE3_3_7.md` — this file.

## Install

In your existing **FYP/parser** terminal with `.venv1` active:

```bash
unzip -o ~/Downloads/fyp_stage3_3_7_multi_branch_feedback.zip
```

Keep the Stage 3.3.6 and earlier Python files in the same folder. The package only introduces new versioned files; it does not overwrite those earlier stages.

## Validate offline before spending API requests

```bash
python -m unittest -v test_stage3_3_7
```

For the complete Stage 2–3.3.7 regression suite:

```bash
python -m unittest -v test_stage3_3_7 test_stage3_3_6 test_stage3_3_5 test_stage3_3_4 test_stage3_3_3 test_stage3_3_2 test_stage3_3_1 test_stage3_3 test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

The provided build passed **261/261 offline tests**, including **16 Stage 3.3.7 tests**, using a reconstructed dependency environment. These tests do **not** establish a live proof success.

## Focused experiment (first)

```bash
python run_original_five_stage3_3_7.py --case maximum_acc
```

Outputs are written under:

```text
parser/runs/evaluations/opus_only_five_stage3_3_7/<run_id>/
└── case_runs/
    └── maximum_acc/
        ├── correctness_local_attempt_02_state_feedback.json
        ├── correctness_local_attempt_02_error_01_goal_evidence.json
        ├── correctness_local_attempt_02_error_01_goal_source.lean
        ├── correctness_local_attempt_02_error_02_goal_evidence.json (if probed)
        ├── correctness_local_attempt_02_error_02_goal_source.lean (if probed)
        ├── correctness_whole_attempt_04_state_feedback.json (if applicable)
        ├── correctness_diagnostics_*.json
        ├── controller_events.json
        └── case_report.json
```

The number and index of `error_NN` files depend on actual Lean diagnostics. A state probe is not guaranteed for every error. Some probes may be omitted because they are unsupported or duplicate an already reported case.

To find all feedback files from your parser terminal:

```bash
find runs/evaluations/opus_only_five_stage3_3_7 -type f \
  \( -name '*_state_feedback.json' -o -name '*_goal_evidence.json' \)
```

The `*_state_feedback.json` files contain `issues` (the compiler error records), `pre_tactic_states` (Lean trace records), `probe_attempts` (selected, duplicate, or unavailable), and provenance metadata. These files are also reflected in the Opus prompt when actual states were obtained.

**Expected research checks:** at least one request with actual `pos` and `neg` proof states when both errors are present and probeable; correct actual-vs-expected hypothesis types; no fabricated goal; and final Lean verification if Opus independently solves the theorem. No particular success is guaranteed because live Opus output is variable.

If an API interruption occurs, use **the exact** `--resume` command printed by the runner and its original run directory. A completed failed proof is not a paused run and should not be resumed.

## Full benchmark (only after focused run is reviewed)

```bash
python run_original_five_stage3_3_7.py
python compare_stage3_3_7_results.py
```

The comparison tool intentionally excludes all earlier focused single-case results and optional stages without a completed five-case run. The best historical complete benchmark remains **Stage 3.2: 2/5 Lean-verified, 14 logical Opus requests**; no Stage 3.3.7 live success is claimed.
