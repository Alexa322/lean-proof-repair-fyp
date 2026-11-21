# Stage 3.3.3 — branch-identity-preserving localized repair

Additive upgrade for the existing Python AST → Lean 4 + Mathlib FYP. This stage fixes a concrete Stage 3.3.2 controller defect: a tactic-only Opus fragment was being treated as though it replaced the `· next h =>` header itself. That made the progress audit reject the candidate with `Original bullet branch header was not preserved`, even though the model was asked to repair only the branch body.

## Installation

Run from the existing `parser/` directory with `.venv1` active:

```bash
unzip -o ~/Downloads/fyp_stage3_3_3_branch_identity_repair.zip
```

Five additive files are included:

- `run_original_five_stage3_3_3.py` — Stage 3.3.2 runner with the Stage 3.3.3 patcher and a separate output directory.
- `stage333_progress.py` — preserves original bullet/case headers while replacing only the body; reuses the audited Stage 3.3.2 progress-selection policy.
- `test_stage3_3_3.py` — focused offline tests for header preservation, indentation, frozen siblings and progress audit.
- `compare_stage3_3_3_results.py` — full-five comparison including Stage 3.3.3; focused runs are not treated as five-case scores.
- `README_STAGE3_3_3.md` — this guide.

## What changed

For a selected branch such as:

```lean
· next h =>
  old_tactic
  old_followup
```

Opus may return only a tactic fragment. Stage 3.3.3 now keeps the original `· next h =>` line byte-for-byte and inserts the new tactics at the original body indentation. If Opus echoes the same header, the duplicate is removed. If it changes the header or introduces a sibling bullet/case, the patch is rejected before Lean. Prefix/suffix source guards remain active.

This is structural editing only. It does not create mathematical tactics, infer proof obligations, or certify a branch. The entire theorem must still compile in Lean, followed by the independent final Lean check.

## Scientific controls retained

- Original five hash-locked Python fixtures and theorem statements.
- Model `claude-opus-5-5`.
- 3 termination requests/function, 4 correctness requests/function, 35 global logical requests.
- No generic templates, engineered theorem-specific proof scripts, schema proofs, proof cache, helper-lemma injection, weakened theorem, `sorry`, `admit`, `axiom`, `unsafe`, or `partial`.
- API transport retries remain separate from logical Opus requests.
- Existing Stage 3.3.2 diagnostic progress policy remains conservative; it activates only on compiler-positioned evidence and source integrity.

## Offline tests

```bash
python -m unittest -v test_stage3_3_3 test_stage3_3_2 test_stage3_3_1 test_stage3_3 test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

Run the focused live experiment first:

```bash
python run_original_five_stage3_3_3.py --case maximum_acc
```

Inspect the run's `localized_patched_proof_*.txt`, `correctness_diagnostics_*.json`, `branch_progress_events.json`, and `controller_events.json`. Confirm that the original `· next h =>` header remains unchanged and only the tactics below it are replaced.

Then run all five cases:

```bash
python run_original_five_stage3_3_3.py
python compare_stage3_3_3_results.py
```

A focused single-case run is not a five-case benchmark. The latest completed full-five baseline remains Stage 3.2 at 2/5 verified theorems. Offline tests do not imply live Opus or Lean success; only the actual Lean compiler and independent final check can verify the theorem.
