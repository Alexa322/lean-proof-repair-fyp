# Stage 3.3.16 — trustworthy goal provenance + type diagnostics

## Why this version exists

Stage 3.3.15 completed three unsuccessful Opus binary-search termination requests. Its new `.fdiv` feedback activated and was delivered to Opus, but the final proposal failed with two `List ℤ` vs `ℕ` type mismatches. Inspection of archived `termination_*_probe_source.lean` files revealed that the previous recurring-goal counter compared `trace_state` targets captured *before* proof tactics. Such entry goals necessarily recur and cannot establish that the proof failed to make progress.

This version corrects that evidence-provenance error and adds narrow compiler-backed type feedback. It **does not** contain, inject, patch, or cache a successful proof. Opus still authors every proposed proof, and only Lean certifies success.

## Package contents

- `run_original_five_stage3_3_16.py` — versioned runner; independent output directory.
- `stage3316_controller.py` — diagnostic-only controller inheriting Stage 3.3.15 behavior.
- `test_stage3_3_16.py` — 13 new offline regression tests.
- `stage316_real_binary_trace_fixtures.json` — archived Stage 3.3.15 proof/error/trace data for diagnostic tests only; never used by the runner to author a proof.
- `README_STAGE3_3_16.md` — this file.

## Changes

1. **Separate entry goals from compiler-failed goals.** The optional `trace_state` inserted before candidate tactics is explicitly classified as `before_candidate_tactics`, with its hashes kept in `pre_tactic_goal_signatures`. It is no longer eligible for `recurring_goal_evidence`.
2. **Conservative recurrence detection.** Report a repeated failure only when two distinct Lean-checked failed attempts have the *same explicit goal printed in compiler error text*, not when an initial goal is replayed by a probe. When compiler error text has no `⊢`, do not invent a failed-goal signature.
3. **General type/syntax diagnostics.** If Lean reports a `List`-vs-`Nat` type mismatch in a candidate containing a field pipeline (`|>.length` or similar), advise Opus to check how Lean parses the expression and its grouping. When a candidate uses `have ... := rfl`, distinguish a type error from evidence that reflexivity was tested and failed.
4. Preserve Stage 3.3.15's `.fdiv` feedback, original five benchmarks, SHA-pinned fixtures, and 3-termination/4-correctness/35-total Opus logical budgets.

## Install inside existing `parser` directory

`.venv1` is already active if your terminal prompt starts `(.venv1)`.

```bash
unzip -o ~/Downloads/fyp_stage3_3_16_goal_provenance.zip -d .
```

## Offline tests (no API calls)

```bash
python -m unittest -q \
  test_stage3_3_8 test_stage3_3_9 test_stage3_3_10 \
  test_stage3_3_11 test_stage3_3_12 test_stage3_3_13 \
  test_stage3_3_14 test_stage3_3_15 test_stage3_3_16
```

Expected for the packaged code against the archived regression environment: **155 tests, OK**. These are offline Python tests, **not Lean verification of an Opus proof**.

## Optional focused run (calls paid Opus API)

```bash
python run_original_five_stage3_3_16.py --case binary_search 2>&1 | tee stage316_binary_search_console.txt
```

Output is isolated in `runs/evaluations/opus_only_five_stage3_3_16/`.

**Recommendation:** the instrumentation flaw is fixed offline, but the patch is not a demonstrated proof-success improvement. Do not rerun `binary_search` repeatedly solely to test warning counters. Consider evaluating the remaining fixed cases (`reverse_acc`, `stack_push_pop`) to establish representative performance before allocating more API requests to a single stubborn theorem.

## Scientific integrity and limitations

- Source Python and theorem headers remain immutable.
- All official proof text must come from Opus. No generator templates or manually successful diagnostic proofs are admitted.
- Only Lean determines success. Diagnostic counters never count as proof acceptance.
- No guarantee of binary-search success; this patch improves evidence reliability, not mathematical proving ability.
- The original Stage 3.3.15 run and its user-visible artifacts remain unchanged.
