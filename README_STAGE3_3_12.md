# Stage 3.3.12 — Evidence-Aware Proof Repair (focused release)

Stage 3.3.12 is an **additive** upgrade to `parser/`. It does not overwrite the Stage 3.3.11 runner, regression tests, fixtures, or experiment records. The package contains **only five files**:

- `run_original_five_stage3_3_12.py` — separate runner and run folder.
- `stage3312_controller.py` — improved termination and correctness feedback.
- `test_stage3_3_12.py` — 17 offline tests.
- `stage3312_reference_fixtures.json` — a small, credential-free evidence snapshot from the three Stage 3.3.11 experiments.
- `README_STAGE3_3_12.md` — this guide.

## Why this stage exists

The actual Stage 3.3.11 focused results were:

| Case | Observation | Missing behaviour |
|---|---|---|
| factorial | 3 Opus responses, all `termination_by n.natAbs`; first rejected for inaccessible `h✝`; 0 verified theorems | The next prompt lost the rejected measure, and the gate did not understand accessor measures |
| maximum_acc | Translation and termination verified; correctness theorem unverified after 4 Opus responses | More targeted handling of Lean-reported `List.foldl` equalities and their initial accumulators |
| binary_search | First termination check regressed, second made no progress, third request received API `capacity_unavailable` | Detect unsupported repeated source/pattern-variable assertions and cross-scope tactic repetition |

These are historical observations, **not** new Stage 3.3.12 results.

## What changed

1. **Rejected-response measure memory.** The controller reports explicit `termination_by` expressions and rejection reasons from **raw** Opus responses, even when rejected before Lean. The old `previous` proof is still the last accepted candidate; rejected text is kept separate. The prompt explicitly says that a rejected proof was not Lean checked.
2. **Accessor measure recognition with compiler gating.** Recognizes a declared parameter within a restricted accessor form, e.g. `n.natAbs` over `(n : Int)`; never assumes arbitrary field paths are equivalent. The reconsideration gate requires Lean evidence of a `sizeOf` obligation and a prior checked failure; it does not infer invalidity from the measure name alone.
3. **Conservative cross-scope repetition tracking.** Keeps exact raw tactic sequences and `have` relation assertions across localized/whole attempts. A previously Lean-failed canonical **complete** proof can be skipped on replay (ignoring only whitespace, comments and renamed local `have` binders). Similar tactic patterns and relations alone generate diagnostic observations; they are never automatically rejected.
4. **Structural fold-goal feedback.** From actual Lean-reported errors or captured `trace_state` records, the prompt distinguishes fold equality and conditional-accumulator alignment from arithmetic automation. No custom theorem lemma or tactic script is supplied.
5. **Compiler-evidence-backed relation checks.** The controller stores whether Lean-reported context lacked a claimed source/pattern-variable relation, and flags a subsequent repeated assertion only when the earlier checked candidate carried that context warning. The assertion is **not** declared false; the model must supply a valid justification.

Additional audit fields: `termination_rejected_measure_memory_events`, `termination_accessor_measure_recognitions`, `cross_scope_repetition_observations`, `unsupported_assumption_replays`, `canonical_replay_guards`, `fold_structural_feedback_events`. All are **controller observations**, not verification outcomes.

## What remains unchanged

- The original five immutable Python functions and original theorem headers.
- The original fixture SHA-256 locks.
- Per-case budgets: **3 termination Opus calls, 4 correctness Opus calls**; global logical budget: **35**.
- Opus is the author of every new proof, including localized fragments. No prewritten proof templates, theorem-specific hardcoded proofs, or cached proof solutions.
- Lean is the sole proof verifier; success requires its independent final check.
- Semantic audit, finite differential testing, and `--publish-combined-check` default off.
- Stage 3.3.11 run-state files are **not** migrated automatically; Stage 3.3.12 uses a new experiment directory.

## Installation

Place or unzip the five files **directly inside your existing `parser/` directory**, alongside the Stage 3.3.11 files. Do not extract into a second nested `parser/` directory. Keep your `.env` private and never add it to GitHub.

From inside `parser/`:

```bash
unzip -o ~/Downloads/fyp_stage3_3_12_evidence_aware.zip
python -m unittest -v test_stage3_3_8 test_stage3_3_9 test_stage3_3_10 test_stage3_3_11 test_stage3_3_12
python run_original_five_stage3_3_12.py --help
```

The **105 offline unit tests passed** in the package author's clean validation copy (88 existing + 17 new). These tests do not call Opus or Lean and do **not** establish mathematical verification.

## Focused live tests — one at a time

Make sure your existing `.venv1` and Lean/Mathlib `MyProject/` environment are available locally; use the same interpreter and API configuration as Stage 3.3.11. Budget controls remain unchanged.

```bash
python run_original_five_stage3_3_12.py --case factorial
python run_original_five_stage3_3_12.py --case maximum_acc
python run_original_five_stage3_3_12.py --case binary_search
```

Review each new `summary.json`, the case's `termination_response_history.json` or `correctness_response_history.json`, and `controller_events.json` before going on. New results are written to:

```
runs/evaluations/opus_only_five_stage3_3_12/<run-id>/
```

**Expected evidence to look for (not promised successes):**

- **Factorial:** the next prompt exposes the pre-Lean-rejected `n.natAbs` history; no incorrect claim that it was Lean checked; measure-reconsideration events occur only when the appropriate compiler evidence is present.
- **Maximum accumulator:** a Lean-reported fold-equality issue causes structural context feedback to appear in the next prompt, and Lean confirms or rejects any model-authored proof.
- **Binary search:** the next whole/localized response history shows repeated relation observations; if the same complete failed proof reappears, its Lean compilation is skipped. An API capacity error must still be reported as an API failure, never as proof success.

**Do not launch a full-five benchmark** until these focused runs demonstrate actual behavioural changes; regression tests alone are insufficient.

## Notes and limitations

- A repeated `n.natAbs` expression does not prove the measure is wrong; the controller cannot force Opus to choose a different one.
- Not every `List.foldl` goal is solved by rewriting the initial accumulator; compiler context remains decisive.
- Finite differential examples do not formally prove equivalence between the original Python program and its Lean translation.
- The runner cannot replay a Stage 3.3.11 checkpoint into a new Stage 3.3.12 run. If you want to resume that *old* binary-search request, use the original Stage 3.3.11 runner and its exact checkpoint.
- API keys, `.env` files, local environments, and historical `runs/` output are intentionally excluded from this release.

## Change summary for your thesis

Stage 3.3.12 implements feedback and strategy-memory changes motivated by observed compiler failures, keeping generation and verification strictly separated. Offline tests validate that this bookkeeping logic behaves as specified; improvements in theorem verification rates remain an **empirical hypothesis** to be evaluated by focused live runs.
