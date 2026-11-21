# FYP Stage 3.3.9 — Proof-State-Aware Repair Controller

Stage 3.3.9 is an additive upgrade built from the uploaded `parser` source.
It does not overwrite or modify Stage 3.3.8 files.

## What changed

1. **Induction-hypothesis alignment audit**
   - Inspects actual compiler-reported hypotheses and goals.
   - Flags a possible textual mismatch when a quantified binder is absent from
     the visible recursive-call arguments in an induction hypothesis.
   - This is a heuristic warning, not a Lean type-checking result.

2. **Goal-shape and compiler-failure classification**
   - Labels visible fold equalities, recursive-function equalities and
     arithmetic/order-shaped goals.
   - Classifies rewrite-target failures, heartbeat/timeouts, termination
     obligations, unsolved goals and type mismatches.
   - Does not create tactics or theorem-specific proof steps.

3. **Proof-strategy history**
   - Records the exact Opus-authored candidate, tactic-name outline, compiler
     verdict and failure labels for each candidate that reaches Lean.
   - Adds bounded attempt history to later Opus prompts.
   - Detects exact normalized proof-text replay and avoids recompiling an
     identical failed candidate. It does not claim semantic equivalence between
     different proof scripts.

4. **Branch-fragment normalization**
   - Preserves the original selected branch/case header and frozen source
     outside the selected repair region.
   - Permits nested branch markers only when they are indented inside the
     selected branch.
   - Rejects same-level sibling/escaping branch markers.
   - Every assembled candidate is still checked as a complete theorem by Lean.

5. **Termination feedback**
   - Labels compiler-reported termination obligations.
   - Reminds Opus to inspect actual recursive-call sites and the declared
     measure, without fabricating goals or supplying a termination proof.

## Preserved experimental constraints

- Original five benchmark functions and theorem statement files.
- Original fixture SHA-256 checks.
- Claude Opus remains the only proof author.
- Lean remains the authority for function termination and theorem correctness.
- 3 termination requests per case, 4 correctness requests per case.
- 35 global logical Opus-request budget.
- Generic proof search, engineered theorem-specific proof templates and cached
  proof solutions remain disabled.
- The run writes to `runs/evaluations/opus_only_five_stage3_3_9/`.
- Publishing to `MyProject/check.lean` remains opt-in; by default the runner
  only creates a run-specific combined `check.lean`.

## Installation

Extract the ZIP directly into your existing `parser` directory. It adds only
new `stage339_*.py` modules, a new runner, a new comparator, a new test file
and this README.

Do not remove or rename any Stage 3.3.8 files.

## Offline regression tests

Run from the existing `parser` directory with its virtual environment active:

```bash
python -m unittest -v test_stage3_3_8 test_stage3_3_9
```

The Stage 3.3.9 tests use synthetic Lean diagnostic fixtures and mocked
structural examples. They do not call Opus or prove the benchmark theorems.

## Recommended execution order

First, run the focused factorial experiment:

```bash
python run_original_five_stage3_3_9.py --case factorial
```

Then the focused maximum-accumulator experiment:

```bash
python run_original_five_stage3_3_9.py --case maximum_acc
```

Focused runs are diagnostic only and must not be reported as a five-case
benchmark. They create separate timestamped run folders.

If the two focused runs complete without controller or infrastructure errors,
run the full original-five benchmark:

```bash
python run_original_five_stage3_3_9.py
```

This is the comparable Stage 3.3.9 evaluation. It has the same 35-request
global budget and original per-case limits.

## Compare against earlier stages

After the full five-case run, locate its `summary.json` and run:

```bash
python compare_stage3_3_9_results.py \
  --stage3_3_9 runs/evaluations/opus_only_five_stage3_3_9/<RUN_ID>/summary.json
```

The comparator auto-discovers prior completed full-five runs where available.
It excludes incomplete/focused experiments rather than treating them as 0/5.

## Important interpretation limits

- An induction-alignment warning is a textual heuristic; it may be conservative.
- A goal-shape label is not a semantic classification by Lean.
- A disappearance of an error from an edited branch is not a branch proof.
- Passing finite Python/Lean examples does not prove full semantic equivalence.
- Only the complete Lean check and independent final Lean check count as proof
  verification.
- No live Opus request or real Lean benchmark was run while building this
  package. The local validation is limited to Python syntax, offline unit
  tests, and CLI argument parsing.
