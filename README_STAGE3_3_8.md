# FYP Stage 3.3.8 — multi-goal Lean proof-state feedback

## Purpose

Stage 3.3.8 fixes a state-loss problem in the Stage 3.3.7 diagnostic pipeline. A Lean `case` label is not a unique goal identifier: one probe can expose multiple different goals under the same printed case. Stage 3.3.8 parses and retains those goals separately, while removing only exact duplicate context-and-goal states.

This is a diagnostic and bounded-repair update. It does **not** author proof tactics, introduce theorem-specific lemmas, weaken the original theorem statements, or treat a trace as proof evidence. Claude Opus remains the only source of new mathematical proof text. The full Lean checker and the existing independent verification remain the sole proof authorities.

## Changes since Stage 3.3.7

1. **Parse every complete goal in a trace.** `stage338_goal_feedback.py` adds `parse_goal_states()` and `analyze_goal_states()`. The old `analyze_goal_state()` interface remains as a backward-compatible first-state wrapper. Display-only hypothesis names such as `h✝` are retained as compiler evidence, not promoted to tactic identifiers.
2. **Deduplicate by state content, not case label.** A state fingerprint is computed from the normalized case label, printed hypotheses and printed goal. Different goals under `case pos` are preserved. Identical states seen from different error-line probes are deduplicated.
3. **Retain more probe output.** Both the ordinary correctness probe and the standalone `have` probe can store up to 12 Lean trace-message blocks and return complete blocks up to a 24,000-character cap. The runner then parses and retains up to **four distinct goal states per Opus prompt**.
4. **Keep the probe budget fixed.** At most four distinct positioned error-line probes are attempted. The existing limit remains 3 termination requests per case, 4 correctness requests per case, and 35 logical Opus requests across the five benchmark cases. Capturing more goals from one probe does not create more model requests.
5. **Improve fold diagnostics.** The textual audit can report visible `List.foldl` function and accumulator differences for a shared list expression. It explicitly labels these as textual observations; it does not claim Lean expressions are unequal or convertible.
6. **Harden branch/case assembly.** The selected original `· next h =>` or `| case =>` header remains byte-for-byte frozen. An exact echoed header may be removed once from Opus output. A changed header or additional sibling/case header is rejected, including a case header written without whitespace after `|`.
7. **Add experiment counters.** Reports include `max_distinct_states_per_prompt`, `multi_goal_feedback_prompts`, and `same_case_multi_goal_feedback_prompts`, alongside the earlier branch and probe counters.

## Files in this update

- `run_original_five_stage3_3_8.py` — versioned benchmark runner; writes to `runs/evaluations/opus_only_five_stage3_3_8/`.
- `stage338_goal_feedback.py` — parser and conservative audit for every Lean goal state.
- `stage338_error_feedback.py` — compiler issue alignment, state fingerprints, fold-shape observations, and prompt formatting.
- `stage338_evidence.py` — multi-message correctness trace retention and existing severity audit.
- `stage338_have_probe.py` — evidence-only `trace_state` probe for a standalone `have` line.
- `stage338_integrity.py` — strict branch/case header assembly.
- `test_stage3_3_8.py` — offline regression tests.
- `compare_stage3_3_8_results.py` — read-only comparison across completed original-five runs.
- `stage338_reference_trace_fixtures.json` — unchanged reference evidence copied from the Stage 3.3.7 package; it is not a new proof fixture.
- `README_STAGE3_3_8.md` — this file.

Keep the earlier Stage 2–3.3.7 modules in the same `parser` folder. This package is additive and uses versioned `stage338_*.py` modules so earlier experiment code remains available for reproducibility.

## Install

In the existing `FYP/parser` folder with `.venv1` active:

```bash
unzip -o ~/Downloads/fyp_stage3_3_8_multi_goal_feedback.zip
```

## Validate offline before spending API requests

```bash
python -m unittest -v test_stage3_3_8
```

The new tests cover:
- multiple goals under one case label;
- multiple cases and display-only hypothesis names;
- state fingerprint stability and duplicate suppression;
- multiple `List.foldl` observations;
- retaining more than two probe messages;
- same-case multi-goal prompt assembly;
- fixed per-prompt state cap and error-line probe budget;
- exact branch/case header preservation and rejection of sibling headers;
- unchanged benchmark cases, fixture hashes and Opus-call budgets.

The offline tests use mocked Lean output where probe execution is involved. Passing them validates the controller and parser logic; it does **not** establish a live Lean proof success.

For the existing regression suites, run the prior Stage 3.3.7 and earlier tests separately as before.

## Focused experiment first

```bash
python run_original_five_stage3_3_8.py --case maximum_acc
```

Review the output under:

```text
runs/evaluations/opus_only_five_stage3_3_8/<run_id>/
└── case_runs/
    └── maximum_acc/
        ├── correctness_*_state_feedback.json
        ├── correctness_*_error_*_goal_evidence.json
        ├── correctness_*_error_*_goal_source.lean
        ├── correctness_diagnostics_*.json
        └── case_report.json
```

In each `*_state_feedback.json`:
- `issues` contains the original compiler issues;
- `pre_tactic_states` contains every selected, distinct state;
- `distinct_probed_cases` lists printed case labels;
- `distinct_probed_states` lists state fingerprints;
- `same_case_multi_goal` marks multiple retained goals sharing a printed case label;
- `probe_attempts` records selected, duplicate, unavailable and capped states;
- `not_a_proof_verdict` remains `true`.

The `*_goal_evidence.json` files separately record how many Lean trace-message blocks were reported, stored and returned. They are probe evidence only.

## Full benchmark and comparison

Only after reviewing the focused run:

```bash
python run_original_five_stage3_3_8.py
python compare_stage3_3_8_results.py
```

The comparison script excludes focused one-case runs and any incomplete five-case run. It does not interpret a missing run as zero theorem successes.

## Scientific controls retained

- Original five Python benchmark functions and fixture SHA256 values are unchanged.
- Original theorem statements and translation path are unchanged.
- Opus remains the only author of new proof tactics.
- No cached theorem proof, theorem-specific proof template, or generated helper lemma is added.
- No `sorry`, `admit`, `axiom`, `unsafe` or `partial` is permitted.
- The same 3 + 4 per-case and 35 global logical Opus-request budgets remain.
- Every candidate is checked by the existing full Lean verifier; no trace-state probe is counted as a verified theorem.
