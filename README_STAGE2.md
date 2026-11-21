# FYP Stage 2 — structured Lean diagnostics for Opus repair

## What changes

This is an **additive** upgrade to Stage 1. It does **not** replace your working
`proto.py`, `promptAgent.py`, `test.py`, or `presentation_opus_only.py`, and it
never edits your fixed theorem statements.

New files:

- `lean_diagnostics.py` — standard-library-only parser/classifier for the error
  strings returned by `test.verify`; extracts **only** goals and hypotheses
  actually printed in compiler diagnostics and produces a bounded prompt.
- `presentation_opus_only_stage2.py` — upgraded live Opus-only demo.
- `run_original_five_stage2.py` — upgraded five-case Opus-only benchmark.
- `test_stage2_diagnostics.py` — 12 new offline tests.

Stage 1 dependencies **already in your parser folder**:

- `semantic_guard.py`, `differential_test.py`, `local_proof_repair.py`
- `opus_demo_sum_list_theorem.txt` (and the `sum_positive` theorem if you choose it)
- `benchmark_five_cases/` for the five-algorithm experiment

Core project dependencies **already in your parser folder**:

- `proto.py`, `test.py`, `promptAgent.py`, `loogle_search.py`, `.env`
- Your sibling `MyProject/` Lake project, with working Mathlib and a pinned
  `lean-toolchain` (your 4.31.0 toolchain is now working).

## Install on Mac

Unzip `fyp_stage2_structured_feedback.zip` to `~/Downloads` or another folder,
then copy these four new Python files into
`/Users/nekurill/Desktop/year4/FYP/parser/`.

You **do not** need to replace your existing Stage 1 files or move your virtual
environment.

```bash
cd /Users/nekurill/Desktop/year4/FYP/parser
source .venv1/bin/activate
python -m unittest -v test_stage2_diagnostics test_reliability_upgrade
```

We ran the same offline suite during packaging: **23 tests passed**. The suite
uses simulated Lean compiler responses, not paid Opus calls or real Lean.

## Run live demo (Opus writes Python and proof)

Edit `presentation_opus_only_stage2.py` near the top to choose:

```python
DEMO_CASE = "sum_list"  # or "sum_positive"
```

Then run in PyCharm, or:

```bash
python presentation_opus_only_stage2.py
```

This is a genuinely risky run and can fail. Its output goes under
`parser/runs/presentation_opus_only_stage2/<timestamp>/`. A successful theorem
produces `MyProject/check.lean`, and the older check file is backed up before
publishing and restored if independent Lean verification fails.

## Run the five original algorithms

```bash
python run_original_five_stage2.py
```

Output goes under `parser/runs/evaluations/opus_only_five_stage2/<timestamp>/`.
Each Lean compile attempt gets a sibling `*_structured_diagnostics.json` file.
Original compiler diagnostics and prompts/responses remain in the logs, so you
can audit the new feedback.

## What the new feedback looks like

For a compiler error from the old `maximum_acc` run:

```text
Issue 1: rewrite_failed
Location: line 21, column 10
Focus: Compare the rewrite pattern with the current goal and hypotheses
Lean case: h
Lean-reported hypotheses:
ih : maximum_acc tail current = ...
Lean-reported goal: ⊢ maximum_acc tail head = ...
Original Lean diagnostic: ...
```

The current goal is extracted *only if it appears after the Lean turnstile `⊢`*
in the diagnostic. This avoids claiming that we obtained the full interactive
Lean state when the compiler did not provide it.

## What Stage 2 is *not*

- Not a full APOLLO proof-block repair engine; that is a later stage.
- Not a machine-readable Lean REPL integration. For now, the tool extracts
  context **conservatively from error strings**. Unreported goals stay unknown.
- Not a semantic equivalence proof for Python vs. Lean; Stage 1 differential
  testing supplies evidence on finite examples only.
- Not an automatic guarantee of higher success rate. We must compare live runs
  against the same fixed input set and token/call budget.

## Study design

Use the same Opus model, maximum attempts, Lean toolchain and original five
Python/theorem files in both Stage 1 and Stage 2. Report theorem success, total
model calls, Lean invocations, run time, and failures caused by network/API
availability separately. Do not count a failed network call as a proof failure.

## Safe fallback

If Stage 2 causes trouble, keep using your existing
`presentation_opus_only_reliability.py` and `run_original_five_reliability.py`.
They are not overwritten.
