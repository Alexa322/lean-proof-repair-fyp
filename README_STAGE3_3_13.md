# Stage 3.3.13 — Binary-search evidence and localized-goal feedback

**Status:** Offline validated; live Opus/Lean experiments NOT performed in the release environment. This stage is additive and preserves all previous Stage 3.3.12 sources and archived results.

## Included files

- `run_original_five_stage3_3_13.py` — independent Stage 3.3.13 runner and results folder.
- `stage3313_controller.py` — generic `have` assertion extraction and conservative contextual feedback.
- `test_stage3_3_13.py` — 10 new regression tests; no Opus/Lean requests.
- `stage3313_reference_fixtures.json` — credential-free snapshots of the three actual 3.3.12 binary-search termination attempts and Lean failures.
- `README_STAGE3_3_13.md` — release guide.

The 3.3.12 binary-search run (`20261121_204620_819187_26ac3e`) was **not** Lean verified. Its three termination candidates had distinct failures: a type mismatch around `h_len`, a localized syntax error, and wrong-type list-length lemma applications plus unresolved arithmetic goals. All three chose `xs.length`; the source/pattern-variable length relationship was not shown as a hypothesis in Lean's printed context. These are observations, not a counterexample to the termination measure.

## Exact improvements

1. **Declaration extraction.** Records explicitly asserted equality and inequality propositions in a single-line `have` declaration with `:= by`, `:= rfl`, or a direct lemma term. This fixes the Stage 3.3.12 undercount; it never evaluates a proposition or supplies its proof.
2. **Compiler-context caution.** If actual Lean diagnostics show both source and generated pattern variables without a displayed equality, and Opus explicitly asserts a relation involving both, the controller writes a *needs justification* observation. Missing printed evidence is **not** evidence the relation is false.
3. **Stronger follow-up explanations.** The next Opus termination prompt identifies previous assertions and type/application errors, explicitly noting that failure of a complete proof is not disproof of every asserted proposition.
4. **Earlier localized goal inspection.** If a localized termination repair would receive only errors and no printed goal, the runner requests an optional `trace_state` diagnostic probe before making its existing Opus request. This adds no Opus requests. The output is labeled diagnostic-only and is not a proof.
5. **New audit records.** Each termination response saves `stage3313_relation_audit_XX.json`. Counters track observed assertions, context cautions, and optional localized trace-state probe attempts/successes. The prior 3.3.12 metrics remain separately available.

### What this does not change

- Exactly five original benchmark fixtures and unchanged SHA-256 checks.
- Exactly 3 termination Opus requests and 4 correctness Opus requests per case; same global budget.
- Opus remains the author of all proof terms. No new hardcoded lemmas, candidates, theorem templates or cached proofs.
- Lean remains the independent verifier. An error count reduction is not proof success.
- Historical stages and run directories remain unchanged. The default combined check is not published over `MyProject/check.lean`.
- The existing measure gate remains conservative; repeated `xs.length` alone is not treated as a failed measure.

## Install and verify on your Mac

Place the five package files directly inside `parser/` alongside `run_original_five_stage3_3_12.py`, `stage3312_controller.py`, and your existing files. Unzip from the downloaded file's *actual* location (the example assumes `~/Downloads`):

```bash
unzip -o ~/Downloads/fyp_stage3_3_13_binary_evidence.zip
source .venv1/bin/activate
python -m unittest -q test_stage3_3_8 test_stage3_3_9 test_stage3_3_10 test_stage3_3_11 test_stage3_3_12 test_stage3_3_13
python run_original_five_stage3_3_13.py --help
```

**Expected offline result:** `Ran 115 tests ... OK` (88 older stages + 17 Stage 3.3.12 + 10 new). This does **not** establish any new Lean proof.

## Next single paid experiment — binary search only

Only after offline tests pass:

```bash
python run_original_five_stage3_3_13.py --case binary_search 2>&1 | tee stage313_binary_search_console.txt
```

Results go to `runs/evaluations/opus_only_five_stage3_3_13/<run-id>/`. Inspect whether the second localized Opus prompt contains an actual Lean goal trace (if available), whether relation claims are visible in the history, and whether termination actually succeeds. Share the complete new run directory as ZIP plus console transcript. **A successful prompt diagnostic is not a Lean-verified theorem.**

## Validation limits

The release was tested with offline unit tests, source checks and parsed archived Lean responses only. No Lean toolchain or Opus API is available in this validation environment. The 3.3.13 runner has not yet been exercised end-to-end on your Mac; further runtime issues are possible. Keep 3.3.12 as the stable baseline and preserve old run folders.
