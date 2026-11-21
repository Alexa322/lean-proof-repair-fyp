# Stage 3.3.4 — Indentation & Branch Integrity

Additive update for the existing Python AST → Lean 4 / Mathlib FYP. Install this package into the existing `parser/` directory after Stage 3.3.3 and its earlier dependencies are already present.

## What Stage 3.3.4 fixes

### 1. Tactic-bullet body assembly

Stage 3.3.3 handled `=>` branch/case headers, but a branch selected from a tactic bullet such as:

```lean
    · simp [old_positive]
      omega
```

could fall through to the older uniform-indentation patcher. If Opus returned several unindented tactics, the controller could produce:

```lean
    · simp [new_tactic]
    rw [ih]
    simp [another_tactic]
```

Stage 3.3.4 preserves the original bullet prefix and assembles the fragment as:

```lean
    · simp [new_tactic]
      rw [ih]
      simp [another_tactic]
```

It removes only common model indentation and retains relative indentation for nested tactic blocks. If Opus echoes the original bullet marker once, the duplicate marker is removed; a new sibling bullet or case header is rejected.

### 2. Header and sibling integrity

For `· next h =>` and `| case =>` branches, the original header remains byte-for-byte unchanged. The replacement is limited to its body. Prefix and suffix hashes protect all unselected proof source. The full theorem is recompiled after every accepted patch.

### 3. Progress audit uses branch identity, not tactic text

For a tactic bullet, branch identity is its exact indentation plus the `·` marker; the tactic text after it is expected to change. For `· next h =>` and `| case =>`, the case pattern remains part of branch identity. This lets the progress audit recognize a compiler-reported error disappearing from an edited branch without claiming that branch is independently proved. The final-attempt sibling redirect remains subject to the existing strict diagnostic and source-integrity checks.

### 4. Narrow deterministic `clear` cleanup

A single `clear x` line is eligible for removal only when all of these conditions hold:

- Lean reports `Unknown identifier x` at that exact source line.
- The immediately preceding nonblank, non-line-comment tactic is `subst x`.
- Both lines have the same indentation.
- No Lean diagnostic is reported at or before the `subst x` line.

The resulting proof is safety-checked and the complete theorem is recompiled. This cleanup authors no mathematical tactic and does not count as an Opus request.

### 5. Version/reporting integrity

The runner, run manifest, per-case report, request configuration and summary all identify Stage `3.3.4`. Results are written to a new directory:

`runs/evaluations/opus_only_five_stage3_3_4/`

The comparison utility treats a focused single-case run as non-comparable to a five-case benchmark.

## Scientific controls retained

- Same five fixed Python fixtures and immutable theorem statements; fixture hashes are copied unchanged from Stage 3.3.3.
- Model remains `claude-opus-5-5`.
- Up to 3 termination requests per algorithm, 4 correctness requests per algorithm, and 35 global logical Opus requests.
- Opus remains the author of substantive proof tactics.
- No generic proof templates, engineered theorem-specific proofs, schema-generated proofs, proof cache, theorem weakening, or injected helper lemmas.
- Every candidate is checked as a complete theorem by Lean. A cleared diagnostic is not a branch proof certificate.
- `MyProject/check.lean` is not published or overwritten by default (`PUBLISH_COMBINED_CHECK = False`).

## Installation

Run in the existing PyCharm terminal with `.venv1` already active and the working directory already set to `parser/`:

```bash
unzip -o ~/Downloads/fyp_stage3_3_4_indentation_branch_integrity.zip
```

No `cd`, virtual-environment activation, or reinstallation of earlier stage files is required if Stage 3.3.3 is already installed.

## Tests

Focused tests:

```bash
python -m unittest -v test_stage3_3_4
```

Full Stage 2–3.3.4 regression suite:

```bash
python -m unittest -v test_stage3_3_4 test_stage3_3_3 test_stage3_3_2 test_stage3_3_1 test_stage3_3 test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

## First live experiment

Run only `maximum_acc` first:

```bash
python run_original_five_stage3_3_4.py --case maximum_acc
```

Inspect the new run folder under `runs/evaluations/opus_only_five_stage3_3_4/`, especially:

- `case_runs/maximum_acc/localized_patched_proof_*.txt`
- `case_runs/maximum_acc/controller_events.json`
- `case_runs/maximum_acc/branch_progress_events.json`
- `case_runs/maximum_acc/case_report.json`
- `summary.json`

The key checks are: the first tactic remains after the original `·`; following peer tactics are indented beneath it; nested indentation is retained; sibling source is unchanged; and a final sibling-only request occurs only after eligible Lean-reported error clearance.

Then, and only after reviewing the focused run, run the full benchmark:

```bash
python run_original_five_stage3_3_4.py
python compare_stage3_3_4_results.py
```

A focused run is not a five-case score. Offline tests establish controller behavior under tested fixtures; only the actual Lean compiler can verify a live theorem.
