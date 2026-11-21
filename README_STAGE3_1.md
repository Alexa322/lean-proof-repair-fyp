# FYP Stage 3.1 — Stateful compiler-guided proof repair controller

This is an **additive patch** for your established Mac layout:

```
FYP/
├── parser/                 # PyCharm Python project; venv already active
└── MyProject/              # Lean 4.31.0 Lake/Mathlib project
```

## What changed, and what didn't

Stage 3 verified **1/5** theorems in the supplied real experiment, versus **2/5** at Stage 2.1. A real failure was that `reverse_acc` continued to request an Opus replacement after Lean reported `No goals to be solved` on a tactic that should simply have been removed. Another was that after removing a redundant `intro` in `maximum_acc`, the next repair used the old proof/old error rather than the newly checked proof and its new type/arithmetic errors.

Stage 3.1 addresses those controller bugs:

1. **Compiler-positioned redundant suffix deletion.** When Lean reports `No goals to be solved` at a tactic, remove that tactic and the rest of its **current proof scope** (not sibling branches), then run the *entire theorem* through Lean again. No Opus call is used for this deterministic editing attempt. The edit is never considered verified unless Lean accepts it and the separate final check passes.
2. **State promotion.** After each successful syntactic edit, if the new Lean check exposes *different* compiler feedback, promote **the edited proof AND the new errors together** to be the next repair context. The original proof and original diagnostic are preserved in the logs, not reused as if they were current.
3. **Avoid nonprogress loops.** Source/dynamic goal signatures ignore shifting line numbers, and repeated local repair sites are blocked. If an edit's compiler feedback is indistinguishable, the edit is rolled back as unproductive.
4. **Escalation.** After a whole-proof initial attempt, the controller can request a tactic-level edit, then escalate to a case/bullet branch edit, with the fourth correctness Opus call reserved for **whole-proof regeneration**. The existing three-call termination path (whole -> `decreasing_by` body -> whole) remains in place.
5. **Audit trail.** `controller_events.json` records the controller's action, source hashes, whether Lean accepted it, whether new feedback was exposed, and the relevant diagnostic categories.

All five Python source fixtures and fixed theorem statements, their SHA-256 checks, the `proto.py` translator, the existing `test.py` checker, model name, and Opus budgets are unchanged. `promptAgent.py` and your original generation rules are not modified. No theorem-specific lemmas, hints, proof schemas, previous proof outputs, or `sorry`/`admit` holes are injected.

**Safety limits:** Stage 3.1 selects repair boundaries from compiler-reported source positions. It does not use Pantograph or interactive proof-state extraction, cannot formally establish Python/Lean semantic equivalence, and cannot guarantee proof success. Its ability to isolate proof scopes is heuristic. The Lean kernel's complete theorem check remains the authority.

## Install

You are already in `parser/` with `.venv1` active, so no `cd` or `source` is needed. Download `fyp_stage3_1_controller_fix.zip` to Downloads and run:

```bash
unzip -o ~/Downloads/fyp_stage3_1_controller_fix.zip
```

This ZIP adds **new files only**, leaving Stage 2, Stage 2.1 and Stage 3 files untouched:

```
run_original_five_stage3_1.py
stage31_controller.py
stage31_localized_repair.py
compare_stage3_1_results.py
test_stage3_1.py
README_STAGE3_1.md
```

## Offline regression tests

```bash
python -m unittest -v test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

In the packaging environment, **114/114 tests passed** (new Stage 3.1 tests and earlier Stage 1–3 tests combined). These use mocked Opus/Lean integration; they **do not** prove the five theorems or constitute a real Lean test on your Mac.

## Run the five-algorithm benchmark

```bash
python run_original_five_stage3_1.py
```

Artifacts are stored in a fresh timestamped directory:

```
parser/runs/evaluations/opus_only_five_stage3_1/<timestamp>/
  summary.json
  summary.csv
  full_console_transcript.txt
  case_runs/<case>/
    controller_events.json
    controller_cleanup_<call>_<round>_candidate.txt
    controller_cleanup_<call>_<round>_verdict.json
    localized_site_<call>.json
    correctness_check_<call>.lean
    correctness_check_<call>_structured_diagnostics.json
    independent_final_check.lean
    check.lean         # only if theorem independently Lean verified
```

The runner only publishes the combined `MyProject/check.lean` if the combined verified theorems compile, backs up the previous file, rechecks `check.lean`, and rolls back on failure. **Caution:** like Stage 3, it will replace `MyProject/check.lean` with the combined verified results after successful checks. Set `PUBLISH_COMBINED_CHECK = False` near the top of `run_original_five_stage3_1.py` to leave your existing `MyProject/check.lean` untouched; the run-specific file will still be created.

## Compare recorded runs

After the Stage 3.1 benchmark finishes:

```bash
python compare_stage3_1_results.py
```

The comparison utility automatically loads the newest Stage 2.1, Stage 3 and Stage 3.1 summaries. To use specific runs:

```bash
python compare_stage3_1_results.py \
    --stage2_1 /path/to/stage21/summary.json \
    --stage3 /path/to/stage3/summary.json \
    --stage3_1 /path/to/stage31/summary.json
```

### Historic observed single runs

| Metric | Stage 2.1 | Stage 3 | Stage 3.1 |
|---|---:|---:|---:|
| Verified theorems | 2/5 | 1/5 | Not yet run on your Mac |
| Opus API calls | 12 | 19 | Not yet run on your Mac |
| Accepted localized patches | Not applicable | 0/9 | Not yet run on your Mac |

The model is stochastic. One run per stage is descriptive, not proof of a causal performance gain. For scientific evaluation, preserve the prior run artifacts and repeat runs under fixed settings, reporting distributions as well as successes.

## Troubleshooting

- `ModuleNotFoundError: stage31_controller`: unzip while in the `parser` directory, where the other runners reside.
- `Mathlib.olean incompatible header`: check that `MyProject/lean-toolchain` still pins Lean 4.31.0 (`lake env lean --version` in `MyProject`).
- `ANTHROPIC_AUTH_TOKEN missing`: the runner uses your existing `parser/.env`; don't upload that file.
- A failed theorem after four Opus correctness calls is recorded as failed, not silently retried beyond the fixed budget.
- All local cleanup candidates are checked with Lean; a compiler error that changes type is **not** considered a verified theorem.
