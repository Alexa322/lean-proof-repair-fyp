# Stage 3.3.1 — bounded structural bullet normalization and branch repair

A focused, **additive** patch for the existing FYP Python-AST→Lean 4 pipeline. It addresses the actual Stage 3.3 `maximum_acc` live failure, where Opus supplied a tactic but omitted the original Lean bullet `·`. The previous controller rejected the output before checking it in Lean. The update also picks a bounded **branch** rather than a single tactic on the second request when multiple distinct Lean errors are located in the same branch.

## Install

With the virtual environment active and the terminal in `/Users/nekurill/Desktop/year4/FYP/parser`:

```bash
unzip -o ~/Downloads/fyp_stage3_3_1_structural_repair.zip
```

The ZIP adds **five new files**:

- `run_original_five_stage3_3_1.py`: new runner; older Stage 3.3 and Stage 3.2 runners untouched.
- `stage331_localized_repair.py`: bounded branch selection, structural normalization, and clearer generic prompts.
- `test_stage3_3_1.py`: regression tests, including an end-to-end mocked run.
- `compare_stage3_3_1_results.py`: read-only historical comparison.
- `README_STAGE3_3_1.md`: this guide.

Keep all previous dependencies (`stage31_controller.py`, `stage31_localized_repair.py`, `stage32_transport.py` including the macOS path fix, `stage32_goal_probe.py`, `stage33_evidence.py`, original `proto.py`, `promptAgent.py`, `test.py`, and fixed `benchmark_five_cases/`). **The original benchmarks, theorem headers, and previous runners must remain unchanged.**

## What changed, and what didn't

1. **Compiler-grounded branch selection.** On a non-final correctness attempt, if multiple *different* Lean errors fall within the same selected source-level `·` or `| ... =>` branch, the controller asks Opus to rewrite that **whole bounded branch**. Errors in different sibling branches are not conflated. The old tactic/branch escalation remains the fallback; the last proof attempt still generates a complete proof. No guessing of Lean goals or algorithm-specific proof templates.
2. **Restore the original bullet, never synthesize a tactic.** If an Opus fragment omits `·` and the selected region's first line already starts with `·`, Stage 3.3.1 reinserts **only that exact structural marker** before the first Opus-authored tactic. It does not alter the model's tactic text, case-header names, sibling branches, theorem headers, function definitions or benchmark source. Responses with multiple bullet/case branches, holes, root `by`, unsafe declarations, and ambiguous code fences continue to be rejected. **The complete revised theorem is recompiled by Lean and independently rechecked** before any verified success is claimed.
3. **Precise, algorithm-agnostic proof-state prompts.** Opus is told to inspect the compiler-reported goal, reconcile an induction hypothesis with the target before applying it, and use valid conversions for `decide` hypotheses; no `maximum_acc`-specific proof or lemma is supplied. Stage 3.3 `trace_state` and severity evidence remain diagnostic-only.
4. **Auditable structural normalization.** New per-case and summary counters `structural_bullet_normalizations` (prepared patches), `structural_bullet_patches_lean_checked`, `structural_bullet_direct_lean_successes`, and `structural_bullet_final_verified` are separate from Opus requests, model-localized proof repairs, and deterministic cleanup. The controller records a `restore_existing_bullet` event with before/after hashes. An Opus-localized repair plus cleanup is not misreported as a directly successful model patch.

**Research invariants:** fixed original five algorithms and hashes, fixed strong theorem headers, `claude-opus-5-5`, up to **3 termination** and **4 correctness** logical Opus requests per case, **35 total** (unchanged), no canned proofs, helper lemmas, cached proof reuse across experiments, `sorry`/`admit`/`axiom`, or theorem weakening. Bounded API retries and checkpoint/replay remain unchanged and tracked separately. All generated Lean goals are supplied by Lean, not invented by the controller. Independent final Lean checks remain mandatory. The benchmark's run-specific `check.lean` is used; `MyProject/check.lean` is not overwritten by default.

## Test first (offline)

```bash
python -m unittest -v test_stage3_3_1 test_stage3_3 test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

Expected with the installed previous-stage modules: **175 tests, OK**. Mocked checks are not live proof certificates. The integration test shows the patch is submitted to the checker and only then recorded as verified *under the mock's explicit verdict*; it does **not** establish the repaired `max` reasoning works on real Lean.

## Focused live test: `maximum_acc`

```bash
python run_original_five_stage3_3_1.py --case maximum_acc
```

A focused single case is explicitly marked **not comparable** to the original five-case metric. Look for `local_branch` followed by `restore_existing_bullet`, `LOCALIZED PATCH`, and a Lean verifier result. A structurally accepted proof may still be **mathematically wrong**; a `type_mismatch`, `simp_no_progress`, or any remaining Lean error means it is **not verified**. Expect the controller to retain actual Lean compiler feedback.

For `factorial` and `binary_search`, the existing termination limitations remain. This patch does not guarantee they will terminate/prove correctly or address the Python/Lean semantic risks of indexing and slices.

## Full five-case benchmark (only after focused test)

```bash
python run_original_five_stage3_3_1.py
```

Saved in `parser/runs/evaluations/opus_only_five_stage3_3_1/<run_id>/`. Resume interrupted cases with the exact emitted command:

```bash
python run_original_five_stage3_3_1.py --resume "/exact/path/from/console"
```

The run has distinct source artifacts, response journal, per-case `controller_events.json`, proof traces, `case_report.json` and `summary.json`. Completed responses may be replayed *only within the same interrupted run*, subject to prompt hash and source integrity checks. Each final success requires the normal Lean compiler and independent final check.

## Compare previous full runs

```bash
python compare_stage3_3_1_results.py
```

This compares Stages **2.1, 3, 3.1, 3.2, and 3.3.1**, adding Stage 3.3 only if a **completed full five-case** Stage 3.3 evaluation exists. Your prior Stage 3.3 `maximum_acc` focused test is deliberately **excluded**, not counted as a 0/5 full benchmark. Pin results explicitly with `--stage2_1 ... --stage3_3_1 ...` or other stage flags. The report separates total logical proof requests, transport retries, localized-assisted verified theorems, structural formatting edits and Lean verdicts. A single run per version remains descriptive rather than statistically controlled.

**Live results are unknown until run on your Mac's Lean 4.31 + Mathlib with Opus.** Passing sample comparisons is not a formal proof of Python↔Lean equivalence; the source semantic audit remains unchanged.
