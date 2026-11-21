# Stage 3.3.5 — Tactic-Line Bullet Assembly Fix

Additive update for the existing parser after Stage 3.3.4. This release fixes a live-path defect exposed by the Stage 3.3.4 `maximum_acc` run.

## Why this patch exists

Stage 3.3.4 correctly assembled a multi-tactic fragment when the selected edit site was `kind == "branch"`. But the first localized repair can be selected as `kind == "tactic_line"` when Lean reports an error directly on a tactic bullet such as `· exact ih head`. That path fell through to the older uniform-indentation inserter.

The resulting invalid source looked like:

```lean
    · have hmax : ... := ...
    rw [hmax]
    exact ih head
```

Stage 3.3.5 routes both bounded branch sites and single-line tactic-line bullet sites through the indentation-aware assembler. The expected result is:

```lean
    · have hmax : ... := ...
      rw [hmax]
      exact ih head
```

For a `tactic_line` site, the assembler fails closed if the original bullet already has child tactics outside the selected one-line edit; it does not silently duplicate or overwrite them. Branch sites continue to use the Stage 3.3.4 frozen-prefix/suffix and sibling-integrity checks.

## Scientific controls retained

- Same five fixed Python fixtures and theorem headers; their fixture hashes are unchanged.
- Same Opus model and four correctness / three termination request caps per algorithm; 35 global logical request cap.
- Opus authors all substantive proof tactics.
- No generic proof templates, engineered theorem-specific proofs, proof cache, theorem weakening, or injected helper lemmas.
- Every candidate is checked as a complete theorem by Lean.
- No verified theorem is published to `MyProject/check.lean` by default.
- This patch does not change the Python-to-Lean translator or the fixed benchmark functions/theorem statements.

## Comparison utility

`compare_stage3_3_5_results.py` compares only completed, comparable five-case runs. A missing completed Stage 3.3.2 full-five summary is now listed as omitted instead of aborting the comparison. Focused runs are never treated as five-case results.

## Install

Run in the existing PyCharm terminal with `.venv1` active and current directory already `parser/`:

```bash
unzip -o ~/Downloads/fyp_stage3_3_5_tactic_line_bullet_fix.zip
```

No `cd`, environment activation, or dependency installation is required when Stage 3.3.4 and prior stages are already installed.

## Focused tests

```bash
python -m unittest -v test_stage3_3_5
```

## Full regression suite

```bash
python -m unittest -v test_stage3_3_5 test_stage3_3_4 test_stage3_3_3 test_stage3_3_2 test_stage3_3_1 test_stage3_3 test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

## First live run

Run only the same failing case first:

```bash
python run_original_five_stage3_3_5.py --case maximum_acc
```

Inspect `runs/evaluations/opus_only_five_stage3_3_5/` and confirm that any multiline repair selected from a `tactic_line` bullet is assembled with its continuation tactics indented inside the original bullet. Then inspect the Lean result. Do not run the full five-case benchmark until this focused run is reviewed.
