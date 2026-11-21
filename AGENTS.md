# Persistent instructions for Codex – Python-to-Lean FYP

## Objective
Research Python-to-Lean 4 semantic translation with Opus-authored proofs and independent Lean checking. This is an experimental research workflow; finite samples or Lean proof of a translation do not themselves prove Python/Lean semantic equivalence.

## Current state
- Latest implementation: `run_original_five_stage3_3_11.py`. Next desired iteration: **Stage 3.3.12**, not yet implemented.
- Current comparison: `compare_stage3_3_11_results.py`; it imports `compare_stage3_3_results.py`.
- Current offline tests: `test_stage3_3_8`, `test_stage3_3_9`, `test_stage3_3_10`, `test_stage3_3_11`. Older runner versions 3.3.7–3.3.10 remain because these tests import them.
- `test.py` is the active Lean verifier/repair engine, not a unit test to remove.
- Refer to `PROJECT_STATUS.md` for last three targeted experiments and next steps.

## Non-negotiable benchmark constraints
- Preserve all five original Python functions and original correctness theorem headers and hash locks.
- Opus is the sole model author of proofs, Lean is the verifier. Do not generate hardcoded proofs, theorem-specific proof templates, or silently weaken proof obligations.
- Per case limits: three termination requests and four correctness requests; global 35 logical Opus calls.
- Do not infer formal semantic equivalence from finite differential tests.
- Do not claim verification without a clean independent Lean check.
- No automatic API usage in offline regression tests; ask before running paid benchmark requests.

## Commands (run from `parser/`)
```sh
python -m unittest -v test_stage3_3_8 test_stage3_3_9 test_stage3_3_10 test_stage3_3_11
python run_original_five_stage3_3_11.py --help
python compare_stage3_3_11_results.py --help
```

## Environment / security
- The current Git repository does NOT include the real Lean project (`MyProject/`); it must be added from the developer machine. Set `LEAN_PROJECT` to the real Lean project directory in the Codex environment, or update the verifier's hardcoded path fallback for portability.
- Install Lean 4 + `lake` + Mathlib using the original project's `lean-toolchain` and `lakefile` once restored.
- Never commit `.env`, `api_key.py`, API keys, `runs/`, or virtual environments. The past credential should be rotated.
- Preserve the Stage 3.3.11 checkpoint and all experiment baselines locally; create only sanitized summaries for publication.
