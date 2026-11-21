# Stage 3.3 — Compiler severity, precise proof-state probes, and proof provenance

This patch is **additive** to the existing `parser/` FYP. It runs the **same immutable original five algorithms and theorem headers**, with the same model (`claude-opus-5-5`), original maximum 35 logical model requests, and the same per-case budgets of 3 termination and 4 correctness requests. Stage 3.2 resume/retry/checkpoint support remains available.

## What is implemented

1. **Separate Lean --json severity audit, without changing acceptance.** If the ordinary verifier fails with a suspected deprecated, warning, or unknown-name diagnostic, a *temporary* Lean run collects actual `severity` (`error`, `warning`, `information`) and source positions. Artifacts are saved as `*_severity_evidence.json` and `*_severity_source.lean`. The original `test.verify` result remains **the sole acceptance decision**; an informative/warning-only audit is never promoted to success. This is especially relevant to the Stage 3.2 `binary_search` `simp_arith has been deprecated` message: the audit reveals its actual current Lean severity rather than assuming it is only a warning.
2. **Tactic-positioned Lean `trace_state` for correctness repairs.** When an actual compiler line selects a tactic or branch repair, Stage 3.3 builds a *diagnostic-only* copy of the exact previous theorem, inserts `trace_state` **at the compiler-reported failing tactic**, and runs Lean through `test.run_lean`. Lean-reported goals are included in the localized Opus prompt if available. Standalone tactics, bullet-with-inline-tactic lines, and inline induction-case tactics are supported conservatively. No line, hypothesis, or goal is inferred if Lean does not print it; the experiment falls back to existing diagnostic feedback. Temporary probes are never used as an accepted proof.
3. **Termination and anonymous-hypothesis guidance.** Stage 3.2 already collects termination `trace_state` on certain failures. Stage 3.3 retains that and explicitly reminds Opus that display-only Lean binder names containing `✝` cannot be referenced literally (the observed factorial failure). Previous compiler severity evidence is appended when available. This is generic diagnostic guidance, **not** a theorem-specific proof hint or scripted proof.
4. **Honest attribution in `case_report.json` and `summary.json`.** `proof_path_attribution` categorizes successful proofs into `opus_whole_only`, `opus_whole_plus_deterministic_cleanup`, `opus_localized_only`, or `opus_localized_plus_deterministic_cleanup`, and leaves failed cases as `not_verified`. Summary counts include `verified_localized_assisted_theorems`, severity audits, goal probes, and the original logical/transport request metrics. An Opus patch that still requires deterministic cleanup is **not** misreported as a directly verified standalone patch.
5. **Descriptive five-stage comparison** covering Stages 2.1, 3, 3.1, 3.2, and 3.3, with strict refusal of single-case/partial comparisons. Runs with infrastructure errors are flagged and cannot silently be treated as clean full-five evaluations.

### Research boundaries

- **Lean still performs both the initial and independent final proof checks** on unchanged candidate proof text. No `sorry`, `admit`, axioms, new helper lemmas, cached proofs, theorem weakening, or modifications to source benchmark functions are introduced.
- The new goal probes can increase runtime because they launch additional Lean compiler processes. They do not consume additional Opus requests.
- `trace_state` and compiler warnings are evidence, **not proof certificates**.
- A current Lean error caused by a deprecated tactic is still a failed proof; Stage 3.3 does not suppress it or substitute a proof.
- Verification of a Lean theorem does not establish formal semantic equivalence between source Python and generated Lean. Existing semantic audits and finite differential tests remain unchanged.
- API retries may give different model outputs; one run per stage is descriptive, not statistical evidence of improvement.

## Installation (Mac)

With `.venv1` active inside `/Users/nekurill/Desktop/year4/FYP/parser`:

```bash
unzip -o ~/Downloads/fyp_stage3_3_proof_state_diagnostics.zip
```

Five **new** files are added; no previous Stage 2–3.2 runner, module, test, original benchmark fixture, `proto.py`, `promptAgent.py`, or `test.py` is overwritten:

```
run_original_five_stage3_3.py
stage33_evidence.py
compare_stage3_3_results.py
test_stage3_3.py
README_STAGE3_3.md
```

It depends on the existing Stage 3.2 macOS path fix (`stage32_transport.py`), Stage 3.2 goal probe, Stage 3.1 controller and localized repair modules, Stage 2.1 diagnostics and guards.

## Offline tests

```bash
python -m unittest -v test_stage3_3 test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

Expected with the packaged versions of the older files: **153 tests, OK**. These use simulated Lean/Opus messages, including a complete mock-runner repair with genuine controller wiring; this is **not** evidence of live Lean theorem success.

## Focused experiment

A lower-cost first check, especially for the previously problematic maximum-accumulator branch or factorial termination:

```bash
python run_original_five_stage3_3.py --case maximum_acc
# or
python run_original_five_stage3_3.py --case factorial
```

Each focused run is clearly labeled **single-case experiment** and cannot be compared as a 5-case result.

## Full five-case benchmark

```bash
python run_original_five_stage3_3.py
```

Saved under `parser/runs/evaluations/opus_only_five_stage3_3/<run_id>/`. `MyProject/check.lean` is **not overwritten by default**. The experiment writes its own `check.lean` and per-case verified proofs if Lean accepts them.

If interrupted by a transient API failure, use the **exact** resume command printed in the terminal. A typical form is:

```bash
python run_original_five_stage3_3.py --resume "/absolute/path/to/runs/evaluations/opus_only_five_stage3_3/<run_id>"
```

Saved Opus responses are replayed, and Lean rechecks are rerun. Do not modify the run ledger, prompts, model, fixtures, or path while resuming.

## Comparison after a completed full run

```bash
python compare_stage3_3_results.py
```

You can pin any stage's exact summary:

```bash
python compare_stage3_3_results.py \
  --stage2_1 /path/to/stage2.1/summary.json \
  --stage3 /path/to/stage3/summary.json \
  --stage3_1 /path/to/stage3.1/summary.json \
  --stage3_2 /path/to/stage3.2/summary.json \
  --stage3_3 /path/to/stage3.3/summary.json
```

Historical baseline: Stage 2.1 **2/5** (12 logical Opus calls); Stage 3 **1/5** (19 calls); Stage 3.1 **1/5** (13 calls, one API-interrupted case); Stage 3.2 **2/5** (14 calls). Stage 3.3 has no live success-rate result until run on your Lean 4.31 + Mathlib Mac setup.

## Diagnostic artifacts

Within each `case_runs/<case>/`:

- `correctness_attempt_*_goal_source.lean` and `*_goal_evidence.json`: diagnostic-only tactic state instrumentation and reported Lean goals.
- `*_severity_source.lean` and `*_severity_evidence.json`: independent compiler severity audit, when a suspicious error triggered it.
- `controller_events.json`: repair actions and outcomes, including hashes of before/after sources.
- `case_report.json`: `proof_path_attribution`, `correctness_goal_probe_files`, `severity_audit_files`, API accounting.
- `VERIFIED_FULL_PIPELINE.lean` / `check.lean`: emitted **only** after normal Lean verification and an independent final recheck.

The experiment's `summary.json` includes aggregate `proof_path_counts`, `verified_localized_assisted_theorems`, diagnostic evidence counts, and `full_benchmark_comparable` for research reporting.
