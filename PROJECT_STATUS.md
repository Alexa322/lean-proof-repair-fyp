# Project handoff: Python → Lean FYP

**Status as of 2026-11-21**

## What exists
- Latest runner Stage 3.3.11, corresponding adaptive controller, diagnostic helpers, comparator.
- Original five fixed benchmarks: factorial, reverse_acc, maximum_acc, stack_push_pop, binary_search.
- Experiment outputs: three focused Stage 3.3.11 runs in the original uploaded archive; local `runs/` remains excluded from Git by design to avoid publishing transcripts or credentials.
- Earlier experimental Python scripts were archived during cleanup; retain that backup until the new repository passes regression checks.

## Latest findings (from the supplied project log and original run summaries)
1. **factorial**: no verified termination in focused Stage 3.3.11 run. Opus repeatedly proposed `termination_by n.natAbs`; the measure-reconsideration gate fired 0 times. Rejected answers were not fully preserved as active prior proofs, and accessor measure recognition was inadequate.
2. **maximum_acc**: translation and termination succeeded, but correctness remained unproved. Outstanding shape involves equality of `List.foldl` expressions with different accumulators despite context that should allow simplification.
3. **binary_search**: termination proof unsuccessful and repeated an unsupported relation between the source list and generated tail length. The focused run paused on an external Anthropic capacity error and has a resumable checkpoint in the source ZIP.

## Next development task: Stage 3.3.12
- Persist measure/strategy history even for responses rejected before Lean.
- Recognize measures such as `n.natAbs` and underlying scalar parameter types while distinguishing hypothesis from compiler evidence.
- Detect tactic/strategy repetition across localized and whole-proof attempts.
- Improve compiler-grounded structural feedback for fold equalities, without supplying theorem-specific proofs.
- Strengthen handling of unsupported compiler-context assumptions.
- Write synthetic offline regression tests for these failures **before** new paid Opus experiments.
- Preserve all benchmark integrity and budgets in `AGENTS.md`.

## Files still required to make a full runnable cloud repo
- Original Lean/Mathlib `MyProject/` with `lakefile`, `lean-toolchain`, and any other project source/config; absent from the uploaded ZIP.
- Configure `LEAN_PROJECT` for the Codex environment; the existing verifier has a developer-local absolute path fallback.
- Install Python dependencies from `requirements.txt` and the Lean toolchain before running offline tests.
- Configure Anthropic token via Codex Cloud secrets only; do not commit.
- Keep full Stage 3.3.11 experiment runs and checkpoint offline or in private protected artifact storage.

## Regression suite
From the `parser/` directory: `python -m unittest -v test_stage3_3_8 test_stage3_3_9 test_stage3_3_10 test_stage3_3_11`.
The supplied project log says 88/88 passed previously; tests have not been independently rerun here with Lean and all Python dependencies installed.
