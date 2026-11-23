# Stage 3.3.14 — Compiler-obstacle and repeated-goal feedback

**Status:** Python-level validation complete; 127/127 offline regression tests pass. **No live Stage 3.3.14 Opus/Lean benchmark has been run.** Stage 3.3.13 remains unchanged.

## Evidence behind this release

The Stage 3.3.13 `binary_search` run did not terminate successfully after three Opus attempts. Lean-only diagnostics built from the archived *failed* attempt #2 isolated three distinct issues:

1. `all_goals { simp_wf }` created a scope/goal-control failure before subsequent bullet tactics could address the remaining goals.
2. `rfl` could not prove a relationship between the source list and pattern-bound head/tail. Making the match equation available and referring to that equality removed the `rfl` mismatch.
3. The resulting `omega` calls struggled with `.fdiv`. Two manually edited variants with an explicit Lean-accepted conversion from `.fdiv` to ordinary division compiled with zero errors. An independent generic arithmetic smoke test still failed, so the conversion by itself is not a complete general-purpose proof procedure.

**Scientific interpretation:** the two passing Lean-only candidate variants are *manual diagnostics*, not independent Opus-produced proofs or a verified official correctness theorem. Do not count them in your benchmark numerator. They are evidence that the original termination obligation is tractable when tactic scope, source/pattern equalities and division reasoning are properly handled.

## What changes

`stage3314_controller.py` reports conservative compiler-backed observations when a *previous official candidate* has failed Lean:

- Braced `all_goals` plus the `unsolved goals` / `No goals to be solved` diagnostic combination: warns about tactic scope and branch accessibility.
- `have ... := rfl` plus a matching Lean type mismatch: warns that reflexivity alone does not establish an unproven relation.
- `Int.fdiv` plus an `omega` failure: warns that justified arithmetic normalization or separately established bounds might be necessary. It deliberately **does not** insert the lemma or a prewritten proof.
- Identical normalized compiler-printed goals across distinct failed attempts: flags a repeated goal state even when the outer proof text changes. Goal comparison is based on actual Lean goal text (with source positions removed), not on fabricated obligations.

`run_original_five_stage3_3_14.py` calls that diagnostic module after independent Lean checks, stores `stage3314_failure_audit_XX.json` and response-history evidence, and reports event counts. Every new flag requires actual Lean errors. These observations are passed to Opus as natural-language feedback for a subsequent model-authored attempt; they do not count as successful proofs or consume new Opus requests.

## What remains unchanged

- Original five Python programs and immutable theorem statements, unchanged SHA-256 fixtures.
- Opus alone writes official termination/correctness proofs; no cached, manually corrected or theorem-specific proof is inserted.
- Lean alone checks success; the controller cannot override verification.
- Same limits: 3 termination requests, 4 correctness requests per case and 35 total logical requests.
- Same semantic/differential audits, pause/resume support, and opt-in combined-check publishing.
- Original Stage 3.3.11/12/13 scripts and archived experiments are retained.

## Files in this update

1. `run_original_five_stage3_3_14.py` — independent runner and Stage 3.3.14 evaluation folder.
2. `stage3314_controller.py` — new compiler-obstacle and goal-replay instrumentation.
3. `test_stage3_3_14.py` — 12 offline unit/integration tests.
4. `README_STAGE3_3_14.md` — this guide.

Place all files directly inside the existing `parser/` directory alongside the Stage 3.3.13 files. **Do not unzip over an existing historical run**. The ZIP contains no credentials, `MyProject`, archived run folders or cached proof.

## Install

You are already in `(.venv1)`, so there is no need to reactivate it. From `parser`:

```sh
unzip -o ~/Downloads/fyp_stage3_3_14_compiler_obstacles.zip -d .
python -m unittest -q \
  test_stage3_3_8 test_stage3_3_9 test_stage3_3_10 \
  test_stage3_3_11 test_stage3_3_12 test_stage3_3_13 test_stage3_3_14
```

Expected offline output: `Ran 127 tests` followed by `OK`.

## One focused experiment

Only after the tests pass:

```sh
python run_original_five_stage3_3_14.py --case binary_search 2>&1 | tee stage314_binary_search_console.txt
```

Results will appear in `runs/evaluations/opus_only_five_stage3_3_14/<new-run-id>/`. Upload the new folder as a ZIP and include the console log if possible. Do not resume a Stage 3.3.13 run using the Stage 3.3.14 runner; each version has its own independent run state and manifest.

## Evaluation targets

1. Does a later Opus attempt avoid the braced `all_goals` mistake after compiler feedback?
2. Does Opus explicitly justify source/pattern list equalities instead of relying on `rfl`?
3. Does Opus normalize or bound `.fdiv` sufficiently to satisfy the actual Lean obligations?
4. Does the repeated-goal detector activate when appropriate, and do failure diagnostics improve without being mistaken for proof success?
5. Does a complete official Opus-authored termination proof pass Lean? Only then can correctness be attempted and evaluated.

### Limits

- The environment used to package this release does not contain a running Lean/Mathlib project or Anthropic credentials, so this is **offline validated only**.
- Tests validate the controller and versioned runner contracts, not proof effectiveness.
- Multiple compiler diagnostics can refer to one underlying issue; count proof outcomes, not just error-message counts.
