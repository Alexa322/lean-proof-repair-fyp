# FYP Stage 2.1 — reliability upgrade (Opus + Lean 4.31)

This release is **additive**. It does NOT overwrite `proto.py`, `promptAgent.py`, `test.py`, `presentation_opus_only_stage2.py`, `run_original_five_stage2.py`, `lean_diagnostics.py`, or any fixed benchmark/theorem source.

It is designed for your layout, with `parser/` and `MyProject/` as sibling directories and a working, pinned `MyProject/lean-toolchain` (Lean 4.31.0).

## Files included

- `run_original_five_stage2_1.py` — fresh fixed-five benchmark with Stage 2.1 feedback, strict proof parsing and compiler-triggered cleanup. Saved runs in `runs/evaluations/opus_only_five_stage2_1/`.
- `presentation_opus_only_stage2_1.py` — fresh single-case demo; retains the explicit multiline Python `if/else` guard from the previous fix. Saved runs in `runs/presentation_opus_only_stage2_1/`.
- `lean_diagnostics_stage2_1.py` — Lean error classifier. Additional classes: `unnecessary_intro`, `simp_no_progress`, `termination_syntax`, `arithmetic_goal`.
- `stage21_proof_utils.py` — one-proof extractor, targeted removal of a compiler-rejected *leading* `intro`, and syntax-only normalization of a compiler-rejected obsolete `termination_by` function prefix.
- `test_stage2_1.py` — 31 new tests, including real-error fixture strings (not live compiler calls).
- `test_stage2_1_python_shape.py` — 4 tests confirming the demo rejects inline conditionals and produces structural recursion with `proto.py`.

## Install on your Mac (from your already active parser venv)

Download `fyp_stage2_1_reliability_upgrade.zip` to your `Downloads` folder. You do **not** need to `cd`, activate the venv again, or replace your old files; you are already inside `parser/`.

```bash
unzip -o ~/Downloads/fyp_stage2_1_reliability_upgrade.zip
python -m unittest -v test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

This should run 58 offline tests (31 + 4 + 12 + 11). We ran this suite here: **58 tests passed**. These are Python/mock tests; they do not constitute a successful real Lean/Opus experiment.

## Run the benchmark

```bash
python run_original_five_stage2_1.py
```

This still uses the **same five original Python files and theorem statements**, verified by existing SHA-256 hashes. Model limits remain: 3 termination calls / 4 correctness calls per case, 35 global; no proof cache or engineered theorem-specific proofs. Lean checks function termination, tests Python/Lean outputs on selected examples, verifies correctness proofs, and rechecks/publishes the verified combined artifact.

Run the smaller demo if desired:

```bash
python presentation_opus_only_stage2_1.py
```

By default, the demo uses `sum_list`. Change `DEMO_CASE` to `sum_positive` near the top of that runner for the other case.

## Exactly what Stage 2.1 changes

1. **Strict Opus response parsing**: Accept a single standalone Lean proof, including one fenced block after explanatory prose. Reject multiple fenced/bare alternatives, incomplete fences and wrong-language blocks. For a bad response, the next model attempt gets the recorded rejection reason; no compiler claim is made.
2. **Compiler-triggered intro cleanup**: If Lean reports `introN` failed due to no remaining binders and the *first* tactic is a named `intro`, generate a copy with that initial line removed. Run the usual proof safety check, then **recompile the full theorem**. Other `intro` uses are not touched.
3. **Explicit Lean 4.31 termination guidance**: Prompts specify the current grammar for `termination_by`, rather than teaching an algorithm-specific decreasing measure. If Lean specifically rejects the older `termination_by function args => measure` form, make a syntax-only copy preserving the Opus-chosen measure and `decreasing_by` body; **recompile the entire function**. Track these cleanups separately in `termination_cleanup_*` counters and artifact files.
4. **More precise errors**: The compiler feedback labels `simp made no progress`, arithmetic failures and obsolete termination syntax explicitly. Goals are only extracted when Lean actually printed a `⊢` line. It is **not** a Lean proof-state API.
5. **Repair prompts discourage unnecessary rewriting**: Opus is asked to preserve the correct parts of earlier proposals where feasible. The script still asks for one full proof in Stage 2.1; actual block-level proof-state repair is deferred to Stage 3.

## Experimental integrity

- **No prewritten algorithm-specific proofs** or generated correctness templates are introduced. Opus still authors termination measures, `decreasing_by` bodies and all correctness proof tactics.
- Compiler-triggered local cleanups are **not purely untouched model outputs**: counts and modified candidates are saved. The final Lean compiler must verify any modification; an attempted cleanup by itself is never treated as a success.
- Stage 2.1 does **not** prove Python/Lean semantic equivalence. AST auditing and finite differential tests remain unchanged. Conservative `INDEX_NOT_PROVEN_IN_BOUNDS` warnings are not silently discarded.
- The previous Stage 2 benchmark had **2/5 Lean-verified algorithms using 15 Opus calls**. A new live Stage 2.1 run is needed to assess improvement. Random model variation means one run is not a controlled causal comparison.
- No model API or local Lean toolchain is available in our packaging environment. **Do not interpret offline unit tests as live proof success.**

## What to send back

Please share the console summary or the `summary.json` from the new `opus_only_five_stage2_1` run. Of particular interest: `termination_cleanup_*`, `local_cleanup_*`, `termination_opus_calls`, `correctness_opus_calls`, and any failed Lean goals.
