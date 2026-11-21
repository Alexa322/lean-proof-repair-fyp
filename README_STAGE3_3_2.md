# Stage 3.3.2 — progress-preserving final sibling repair

**Additive Python upgrade for the existing Final Year Project Python AST → Lean 4 + Mathlib translator.** The change addresses the actual Stage 3.3.1 `maximum_acc` trace. A third Opus response corrected the positive `· next h =>` case enough that Lean no longer reported an error there; only a `simp made no progress` error remained in the negative sibling. The previous runner nevertheless spent the fourth/final correctness call regenerating the entire proof. Stage 3.3.2 instead *may* target that remaining sibling, but only when the complete Lean diagnostic and source audit supports the decision.

## Installation

Activate `.venv1` and change into `/Users/nekurill/Desktop/year4/FYP/parser` before installation:

```bash
unzip -o ~/Downloads/fyp_stage3_3_2_progress_preserving_repair.zip
```

Five **new, additive** files are included. Earlier files must stay installed (including the fixed `stage32_transport.py` macOS path module), but none are overwritten:

- `run_original_five_stage3_3_2.py` — runner with guarded final-request redirection, full Lean checks, preserved checkpointing and additional summary fields.
- `stage332_progress.py` — compiler-sourced branch progress audit, conservative same-level sibling selection and final localized prompt. Does not generate proof tactics or hidden lemmas.
- `test_stage3_3_2.py` — source-integrity, targeting and mocked end-to-end regressions.
- `compare_stage3_3_2_results.py` — read-only comparison of **completed full-five** experiments; focused Stage 3.3 and 3.3.1 runs are omitted.
- `README_STAGE3_3_2.md` — these notes.

### Preserved scientific controls

The five **original, hash-locked** Python fixtures and original strong theorem headers are unchanged. Model: `claude-opus-5-5`. Maximum Opus logical calls: **3 termination per function**, **4 correctness per function**, **35 total**. No prepared algorithm-specific mathematical proof text, generic proof templates, cached proofs from another experiment, helper lemma injection, theorem weakening, `sorry`, `admit`, `axiom`, `unsafe`, or `partial`. Opus authors all substantive Lean proof tactics. Existing deterministic, compiler-triggered *structural* cleanups remain separately audited. Model transport retries are counted separately from logical model calls. Every accepted proof requires the real Lean compiler and independent final Lean check.

## What the new controller actually does

1. After each accepted **branch-scoped** Opus replacement and complete Lean check, compare the *prior* and *current* compiler errors using their real positions, the actual edited source region, and the immutable surrounding proof.
2. The narrow `reported_errors_cleared_in_edited_region` condition requires the old branch to have a positioned error, the new branch to have none, a reduction in total reported errors, **identical diagnostic content in the unedited sibling**, and unchanged source outside the selected branch. Unknown positions, new diagnostics, changed sibling errors or broken source boundaries make the result **inconclusive**, not successful.
3. A positive result is **only evidence that the previous compiler errors were no longer reported**. Lean elaboration can suppress or cascade errors; this is **not an independently verified branch**, nor a proof that the patched theorem is valid.
4. On the **fourth** correctness request, after progress from an earlier **branch** edit, request Opus to rewrite **only the remaining same-indent sibling bullet** if every remaining compiler error is located there, it was not previously attempted with identical feedback, and the proof digest matches. The preceding candidate and all other source lines remain frozen.
5. If those criteria do not hold, retain the original fallback: a complete Opus-authored proof. Never automatically label a partial branch success as a verified theorem.

`report['branch_progress_events']` captures the observed error counts, source hashes and qualification/rejection reasons. Summary/case counters include `branch_error_clearance_events`, `final_progress_preserving_sibling_requests`, `final_progress_preserving_sibling_lean_checks`, `final_progress_preserving_sibling_verified`. These are **not** equivalent to formally verified sibling branches. The last counter increments only after the complete theorem passes the **independent final Lean check**.

The proof-origin accounting from Stages 3.3 and 3.3.1 is preserved, as are `structural_bullet_normalizations`, API transport records, the semantic-risk audit, Python/Lean differential example results, and run-specific `check.lean` publication (no default overwrite of `MyProject/check.lean`).

## Test offline before any paid Opus experiment

```bash
python -m unittest -v test_stage3_3_2 test_stage3_3_1 test_stage3_3 test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

**Expected:** `Ran 193 tests` / `OK`. Offline tests include mock verification of a four-call workflow; they do **not** imply a live Lean proof. If the count differs or tests fail, send the traceback and do not make an expensive live run yet.

## First live experiment: only `maximum_acc`

```bash
python run_original_five_stage3_3_2.py --case maximum_acc
```

Inspect `case_runs/maximum_acc/controller_events.json` and the `summary.json`:

- A previous branch change may yield `branch_diagnostic_progress` with `reported_errors_cleared_in_edited_region`.
- If the remaining Lean error is in the unedited sibling, the final request should show `local_branch` with reason `final_progress_preserving_sibling`, rather than `whole_proof`.
- `final_progress_preserving_sibling_requests` describes **the controller's selection**, not whether Lean proves the theorem.
- If the condition is not met, a final `whole_proof` remains valid and expected. The controller **does not guarantee** that this nondeterministic Opus run will follow the same proof/error sequence as Stage 3.3.1.
- The final published theorem and any success must be checked independently by Lean; otherwise status remains `correctness_not_verified`.

One focused run is **not** a five-case benchmark. The last complete benchmark baseline remains **Stage 3.2: 2/5 theorems verified, 14 logical Opus requests**.

## Full fixed-five benchmark after the focused run

```bash
python run_original_five_stage3_3_2.py
python compare_stage3_3_2_results.py
```

Outputs: `parser/runs/evaluations/opus_only_five_stage3_3_2/<run_id>/`. Interrupted runs can be resumed using the exact command printed by the runner:

```bash
python run_original_five_stage3_3_2.py --resume "/exact/run/folder/from/console"
```

The comparison requires all five original cases and a completed run. A Stage 3.3/3.3.1 focused result is **not** counted as 0/5 and is deliberately omitted. You may pin a historical report using flags like `--stage3_2 /absolute/path/to/summary.json` or `--stage3_3_2 /absolute/path/to/summary.json`.

## Limits

- A reduction in compiler errors is not a formal proof and may be misleading if elaboration errors are cascaded; Stage 3.3.2 intentionally fails closed in uncertain cases.
- The proof-state probe is diagnostic-only and cannot certify a branch.
- Real Opus and the user's Mac Lean 4.31 + Mathlib verification cannot be reproduced by the offline tests in this package. Live success is presently unknown.
- Lean correctness of generated definitions **is not** formal equivalence between Python and Lean. Existing indexing/slicing risks still require semantic review.
