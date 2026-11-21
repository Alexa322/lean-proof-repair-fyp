# Stage 3.3.11 — Measure-Aware, Context-Guided Termination Repair

Stage 3.3.11 is an additive upgrade to the existing `parser/` project. It keeps
Stages 3.3.8, 3.3.9, and 3.3.10 intact and writes experiment output to a separate
folder.

## What this version changes

### 1. Exact termination-measure history

For every Opus termination response, the runner records the exact
`termination_by` expression when it can be recovered. Whitespace is normalized
for comparison; different Lean expressions are **not** assumed to be
semantically equivalent.

The measure is recorded in:
- `termination_response_history.json`
- `termination_strategy_history.json`
- `case_report.json`
- `summary.json`

A repeated measure is reported to Opus as history, not automatically rejected.

### 2. Conservative measure-reconsideration gate

Stage 3.3.10 always reserved attempt 2 for a localized `decreasing_by` body
repair when the first candidate compiled but failed. That freezes the measure.

Stage 3.3.11 adds a narrow, evidence-based exception: when the actual Lean
diagnostic contains a `sizeOf` decrease comparison for a simple scalar
parameter measure (for example, an `Int` parameter), the controller does not
use the frozen-measure local repair for attempt 2. It gives Opus a new complete
termination-proof request, so Opus may independently reconsider the measure.

This gate does **not** select or suggest a replacement measure. It does not
declare a measure invalid. It only recognizes the reported compiler shape and
preserves the opportunity for a new whole-proof proposal.

For other failures, including list-length decrease obligations, the existing
localized body-repair path remains available.

### 3. Compiler-context feedback

The controller classifies actual Lean messages for:
- coercion notation with no expected type;
- unavailable constants, identifiers, and tactics;
- actual/expected type mismatches and failed application unification;
- failed `contradiction` and `rfl` attempts;
- `split` when the goal has no splittable `if`/`match`;
- unresolved arithmetic and simplification with no progress;
- attempted relationships between source parameters and generated pattern
  variables when the compiler context does not report that relationship.

The feedback quotes compiler evidence and asks Opus to inspect the actual
context. It does not invent hypotheses, declarations, proof states, tactics,
lemmas, or proof certificates.

### 4. Audit metrics

New report fields include:
- `termination_measure_history_records`
- `termination_distinct_measure_count`
- `termination_repeated_measure_observations`
- `termination_measure_reconsideration_gate_events`
- `termination_context_diagnostic_events`
- `termination_context_diagnostic_counts`

These are controller observations, not proof-verification results.

## What remains unchanged

- The same five original Python benchmark fixtures and theorem headers.
- Original fixture SHA-256 locks.
- Opus remains the only author of model-generated termination and correctness
  proofs.
- No theorem-specific proof templates, cached proofs, generic proof search,
  weakened theorems, or Python-function changes.
- Lean remains the sole proof verifier; every final theorem receives the
  independent final Lean check.
- Per-case budgets: 3 termination requests and 4 correctness requests.
- Global logical Opus request budget: 35.
- Existing semantic audit and finite differential examples.
- Existing Stage 3.3.10 correctness-repair controller.

A successful translation, termination check, finite differential sample,
diagnostic classification, or unit test is not a formal proof of Python/Lean
semantic equivalence.

## Installation

Extract this package **inside the existing `parser/` directory**, alongside
`promptAgent.py`, `proto.py`, `test.py`, `benchmark_five_cases/`, and the
Stage 3.3.10 modules.

If Terminal is currently in the `FYP` parent directory:

```bash
unzip -o ~/Downloads/fyp_stage3_3_11_measure_aware.zip -d parser
cd parser
```

If Terminal is already in `parser/`:

```bash
unzip -o ~/Downloads/fyp_stage3_3_11_measure_aware.zip
```

Do not extract into the `FYP/` parent directory.

## Offline regression tests

With the existing `.venv1` active and the current directory set to `parser/`:

```bash
python -m unittest -v test_stage3_3_8 test_stage3_3_9 test_stage3_3_10 test_stage3_3_11
```

The tests use synthetic or archived compiler-message fixtures. They validate
parsing, history, controller decisions, and compatibility. They do not prove
any theorem.

## Focused experiments

Run the three cases that motivated this upgrade, one after another:

```bash
python run_original_five_stage3_3_11.py --case factorial
python run_original_five_stage3_3_11.py --case maximum_acc
python run_original_five_stage3_3_11.py --case binary_search
```

Factorial is expected to exercise the measure-reconsideration gate when Lean
reports the scalar `sizeOf` decrease obligation. Binary search exercises the
context-feedback path. These are experiment targets, not promised proof
outcomes.

Do not interpret focused single-case runs as a full-five benchmark score.

## Full five-case benchmark

After reviewing the focused results:

```bash
python run_original_five_stage3_3_11.py
```

The runner uses the existing `.env`/model configuration and the Lean project
already configured by the existing project. No API key or `.env` file is
included in this package.

Results are saved separately under:

```text
runs/evaluations/opus_only_five_stage3_3_11/
```

The combined `MyProject/check.lean` is not overwritten unless
`--publish-combined-check` is explicitly supplied.

## Compare completed full-five runs

```bash
python compare_stage3_3_11_results.py --help
python compare_stage3_3_11_results.py
```

Focused single-case runs are excluded from full-five comparisons. Supply exact
summary files with `--stage3_3_8`, `--stage3_3_9`, `--stage3_3_10`, or
`--stage3_3_11` when needed.
