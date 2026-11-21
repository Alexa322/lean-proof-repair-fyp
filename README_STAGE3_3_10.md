# Stage 3.3.10 — Adaptive Proof Repair Controller

This is an additive upgrade for the existing `parser/` project. It does not replace
Stage 3.3.8 or Stage 3.3.9. Keep both older runners and their output folders for
reproducibility.

## What changes

Stage 3.3.10 adds four controller-level capabilities:

1. **Compiler-derived progress accounting.** Every checked repair event records
   before/after diagnostic fingerprints, issue counts, and a progress label:
   `verified`, `no_progress`, `diagnostics_reduced`, `mixed_change_with_reduction`,
   `changed_diagnostics`, `regressed`, or `inconclusive_no_reported_diagnostics`.
   A progress label is diagnostic metadata, never a proof verdict.
2. **Response-level strategy history.** Every Opus response is recorded, including
   malformed or unsafe responses rejected before Lean. Lean-checked strategies are
   stored separately from raw response history.
3. **Adaptive repair-scope selection.** A localized repair with no progress escalates
   to a whole-proof request. A whole-proof attempt with no progress may switch to a
   distinct compiler-positioned local repair site. The final correctness budget slot
   remains a whole-proof request, preserving the existing policy.
4. **Goal classification from actual trace evidence.** Fold-goal and induction-alignment
   counters are derived from unique Lean `trace_state` records actually included in
   an Opus prompt, rather than only from the compiler-error parser.

Similar tactic signatures are advisory only. They are not automatically rejected,
because different proof terms can share tactic names. Exact duplicate proof text
continues to be blocked before a redundant Lean compilation.

## What does not change

- The same five original Python fixtures and theorem headers are used.
- Fixture hashes must match Stage 3.3.9.
- Opus remains the only author of model-generated termination and correctness proofs.
- No generic proof search, engineered theorem-specific proof templates, cached proofs,
  theorem weakening, or Python-function changes are introduced.
- Lean remains the sole proof verifier; final theorems receive the independent check.
- Per-case budgets remain 3 termination calls and 4 correctness calls.
- Global logical Opus request budget remains 35.
- Existing semantic audit and finite differential examples remain as in Stage 3.3.9.

## Install

Extract this package **inside the existing `parser/` directory**, alongside
`promptAgent.py`, `proto.py`, `test.py`, and `benchmark_five_cases/`.

If your terminal is currently in the `FYP` parent directory:

```bash
unzip -o ~/Downloads/fyp_stage3_3_10_adaptive_repair.zip -d parser
cd parser
```

If your terminal is already in `parser/`:

```bash
unzip -o ~/Downloads/fyp_stage3_3_10_adaptive_repair.zip
```

Do not extract into the `FYP/` parent directory.

## Offline regression tests

With the existing `.venv1` active and current directory `parser/`:

```bash
python -m unittest -v test_stage3_3_8 test_stage3_3_9 test_stage3_3_10
```

The tests use synthetic compiler diagnostics. Passing them validates parsing,
bookkeeping, controller decisions, and compatibility only; it does not prove
any theorem.

## Run experiments

Start with the focused cases that motivated this upgrade:

```bash
python run_original_five_stage3_3_10.py --case factorial
python run_original_five_stage3_3_10.py --case maximum_acc
python run_original_five_stage3_3_10.py --case binary_search
```

Each command creates a separate single-case experiment. Do not interpret a focused
run as a full five-case score.

After focused runs, launch the complete benchmark:

```bash
python run_original_five_stage3_3_10.py
```

The runner requires the existing `parser/.env` configuration, an Opus model selected
through the existing configuration, and the Lean project already configured by
`test.py`. No API key is included in this package.

The combined `MyProject/check.lean` is not overwritten unless you explicitly pass
`--publish-combined-check`.

## Output

Results are saved separately under:

```text
runs/evaluations/opus_only_five_stage3_3_10/
```

Important new files per case:

- `correctness_response_history.json` — all Opus correctness responses, including
  responses rejected before Lean.
- `termination_response_history.json` — all Opus termination responses.
- `repair_strategy_history.json` — Lean-checked correctness strategies with
  before/after diagnostic fingerprints and progress labels.
- `termination_strategy_history.json` — Lean-checked termination strategies.
- `controller_events.json` — durable decisions and progress measurements.
- `*_state_feedback.json` — actual Lean state evidence; pre-tactic and compiler
  error states remain distinct.

The summary adds:
- `opus_response_history_records`
- `lean_checked_strategy_records`
- `strategy_repetition_observations`
- `nonprogress_repairs`
- `regressed_repair_events`
- `progressing_repair_events`
- `adaptive_progress_metrics`
- `goal_shape_classification_counts`
- `compiler_classification_events`

`nonprogress_repairs` is derived from persisted controller events for correctness
and termination checks. A changed diagnostic is not automatically progress; only
a reduction in reported diagnostics is counted as a progressing repair event.

## Compare completed full-five runs

```bash
python compare_stage3_3_10_results.py --help
python compare_stage3_3_10_results.py
```

You can supply exact summary files using `--stage3_3_8`, `--stage3_3_9`, and
`--stage3_3_10`. Focused single-case runs are deliberately excluded from the
full-five comparison.

## Important interpretation

A successful Python-to-Lean translation, termination check, finite differential
sample, goal-state probe, progress label, or unit test is not a formal proof of
Python/Lean semantic equivalence. A theorem is counted as verified only after the
complete theorem passes Lean and the independent final Lean check.
