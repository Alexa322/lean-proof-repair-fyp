# Stage 3.3.15 — Real-Run-Grounded Termination Feedback

## Why this stage exists

The **focused Stage 3.3.14 `binary_search` run** finished without a verified termination proof after three logical Opus requests. Its new scope, reflexivity, division, and recurring-goal warning counters all remained zero. Inspection of its actual `stage3314_failure_audit_{01,02,03}.json` files and controller source explained an important false-negative:

- `stage3314_controller.audit_termination_failure` searched the **proposed termination tactic block** for `.fdiv`. However, Opus used short tactic blocks, while `.fdiv` occurred in the **fixed translated function and Lean's arithmetic error**.
- Its goal-repetition heuristic read only goals embedded in compiler error messages containing `⊢`; the observed `omega could not prove` messages lacked that text. A separate **Lean `trace_state` probe** did report two actual goals, but the heuristic did not reuse them.
- The final attempt's `simp` calls produced two `simp made no progress` errors. Fewer diagnostic entries were not a Lean success.

This stage corrects those controller-evidence blind spots. **It does not incorporate manually fixed proofs or change the mathematical benchmark.**

## Files to install

The ZIP contains exactly five additions:

- `run_original_five_stage3_3_15.py` — versioned focused-run entry point.
- `stage3315_controller.py` — general-purpose compiler-evidence classification and diagnostic feedback.
- `test_stage3_3_15.py` — 15 new offline regression tests.
- `stage315_real_binary_trace_fixtures.json` — small, trimmed records extracted from Stage 3.3.14's *actual* failed Lean messages and `trace_state` output; **no proof templates**.
- `README_STAGE3_3_15.md` — this document.

**Requires** all existing Stage 3.3.14 and earlier source files. Extract into the root `parser/` folder. It does not overwrite previous runner/controller versions.

## Installation (macOS, when already in parser/ and `.venv1` is active)

```bash
unzip -o ~/Downloads/fyp_stage3_3_15_real_run_feedback.zip -d .

python -m unittest -q \
  test_stage3_3_8 \
  test_stage3_3_9 \
  test_stage3_3_10 \
  test_stage3_3_11 \
  test_stage3_3_12 \
  test_stage3_3_13 \
  test_stage3_3_14 \
  test_stage3_3_15
```

Expected offline baseline on the preserved project: **142 tests, OK**. If the ZIP is stored somewhere other than `~/Downloads`, change its source path. Do not run `source .venv1/bin/activate` again if your prompt already shows `(.venv1)`.

## How to test the controller change

Offline checks are free of Opus requests. After they pass, **one new focused** experiment (which calls Opus and may incur costs) is:

```bash
python run_original_five_stage3_3_15.py --case binary_search 2>&1 | tee stage315_binary_search_console.txt
```

The output is written to `runs/evaluations/opus_only_five_stage3_3_15/<run-id>/`. Preserve this directory and the console transcript. The three logical termination requests remain the original per-case maximum; the four correctness requests remain available only after a Lean-verified terminating function. An interrupted run can be resumed using `--resume` with the **Stage 3.3.15** run-directory path.

## What the change does

1. **Division evidence:** `audit_termination_failure(proof, errors, definition)` now detects an `omega` arithmetic failure where the Lean error contains `.fdiv` and the fixed definition also contains `.fdiv`. Opus does **not** have to mention `.fdiv` in the tactic block. The resulting prompt identifies the *class* of the missing reasoning rather than supplying a lemma or proof.
2. **Actual failed goals:** The runner already acquires Lean `trace_state` for selected termination repairs. Stage 3.3.15 fingerprints goal targets printed by that probe (`⊢ ...`), stores them against the failed attempt, and can flag an **exact same target** on a later failed attempt. Error locations and line wrapping do not affect the signature. A goal is never fabricated from a tactic error without an actual Lean `⊢`.
3. **Simplification failure:** When Lean reports `simp made no progress`, the prompt explicitly identifies that failure. This is not treated as evidence that the mathematical goal is false.
4. **Measurable audit:** Division warnings and repeated-goal observations are counted, and the observed record is persisted in `stage3315_failure_audit_*.json` and `termination_response_history.json`.

## Scientific integrity and remaining limits

- The **original five Python inputs**, **original five correctness theorem statements**, fixture SHA256 hashes, semantic audit policy, logical Opus model-call budget, transport handling, and independent Lean verification are unchanged.
- No fixed termination proof, theorem-specific tactic, cached proof, manual diagnostic variant, or Lean result bypass has been inserted into the runner.
- On the source snapshot, `python -m unittest` passed **142/142 offline tests**, including 15 new regression tests against the actual Stage 3.3.14 compiler messages.
- **No live Stage 3.3.15 Opus/Lean benchmark has been run yet.** A controller warning is evidence of improved feedback, not a theorem-verification success. The earlier manually altered Stage 3.3.13 proof variants remain diagnostic-only, not official benchmark successes.
- Matching goal hashes reflect normalized **textual identity only**, not alpha-equivalence, mathematical equivalence, or an inability to prove the goal.
- If `trace_state` is unavailable, the runner continues without inventing goals or treating the absence of a probe as a successful proof.

## Evidence to send back

Upload the new Stage 3.3.15 run directory as a ZIP and `stage315_binary_search_console.txt`. Main inspection targets are `termination_response_history.json`, `stage3315_failure_audit_*.json`, `termination_check_*.lean`, `termination_diagnostics_*.json`, `run_manifest.json` and `summary.json`.
