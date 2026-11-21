# Stage 3.2 — Reliable API calls, checkpoint/resume, focused tests

For the existing Mac FYP layout (`parser/` with active venv, sibling `MyProject/` with Lean 4.31.0 + Mathlib). This patch adds files **without replacing** `proto.py`, `promptAgent.py`, `test.py`, Stage 2.1, Stage 3, Stage 3.1, or any benchmark fixture.

## What it actually implements

1. **Bounded retry after transient Opus transport errors.** This outer wrapper retries `APITimeoutError`, `APIConnectionError`, HTTP 408/409/425/429 and 5xx, with bounded exponential backoff (default two *extra* attempts). Authentication, invalid requests, and non-transport errors fail immediately. The existing Anthropic SDK may perform its own retries inside `promptAgent.ask_opus()`; those lower-level HTTP attempts are not visible to Stage 3.2.
2. **Durable request journal** at `opus_request_ledger.json`. Every logical Opus proof request has a stable `(case, phase, attempt)` identity, model and prompt fingerprint, and separately logged outer transport attempts. A fully received response is written and SHA-256-verified. It is replayed from disk when resuming; **no second Opus call** is made for that saved response. If a connection fails, the pending request is retained and can be retried on resume without taking another logical proof-attempt slot.
3. **Resumable benchmark.** On exhausted transient retry attempts, Stage 3.2 stops and writes `run_state.json`, `summary.json` and a per-case report with `paused_api_error`. Completed cases are skipped when resuming. The interrupted case reconstructs its previous state by replaying saved Opus responses and **rerunning the real Lean checks**; it does **not** claim to serialize Lean's interactive proof state. This repeat compilation can take time. The full transcript is appended, not overwritten.
4. **Separate call accounting.** `direct_opus_calls` and `logical_opus_requests` are proof-candidate requests (global max 35, per-case max 3 termination/4 correctness); `api_attempts_started` includes actual outer transport retries and retries following resume. `outer_retry_invocations`, `transient_api_failures`, completed/pending counts and replay counts are reported separately. SDK-internal HTTP retries are unobservable.
5. **Optional compiler-grounded termination goal probe.** When the existing compiled termination candidate failed but the diagnostic omitted an explicit goal, a *temporary* Lean file inserts `trace_state` ahead of the Opus-authored `decreasing_by` tactics to ask Lean for its current state. The probe result is separately logged and may be included in the next Opus prompt. The probed file is never accepted as a proof or published. Probes are cache-verified on resume. Some Lean errors will not provide useful state even with a probe.
6. **Focused mode** `--case reverse_acc` (or one of the other original five); it is explicitly marked a **single-case experiment**, not a completed 5-case benchmark.
7. **Stricter output instruction** to return one Lean code block. Ambiguous multi-proof/model responses still fail validation; they are not silently selected or counted as compiled proofs.

The original five Python sources, human-reviewed immutable theorem statements, 35-request global budget, three termination and four correctness requests per case, and kernel verification requirements remain unchanged. No generic proof templates, proof caches, or theorem-specific hints are introduced. Localized proof repair is still Stage 3.1's source-based approach; this update is primarily about resilience.

## Installation

You are already inside `parser/` with your venv active:

```bash
unzip -o ~/Downloads/fyp_stage3_2_reliable_resume.zip
```

Files added:

```
run_original_five_stage3_2.py
stage32_transport.py
stage32_goal_probe.py
compare_stage3_2_results.py
test_stage3_2.py
README_STAGE3_2.md
```

These depend on your existing Stage 3.1 and earlier files, including `stage31_controller.py`, `stage31_localized_repair.py`, `stage21_proof_utils.py`, `lean_diagnostics_stage2_1.py`, `semantic_guard.py`, and `differential_test.py`.

## Tests (offline)

```bash
python -m unittest -v test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

The packaging environment passed **136 offline tests**. The Stage 3.2 tests include mocked successful API retries, timeouts, repeated and resumed requests, rejecting changed prompts or tampered response files, one-case real runner wiring with mock Opus/Lean, a full-run interruption followed by resume, goal probing, and prior Stage 1–3.1 regressions. This is **not** a real Opus/Lean proof success claim.

## Run a focused diagnosis (recommended first)

```bash
python run_original_five_stage3_2.py --case reverse_acc
```

The new run's `summary.json` will have `single_case_experiment: true` and `full_benchmark_comparable: false`.

## Run all five original algorithms

```bash
python run_original_five_stage3_2.py
```

By default, Stage 3.2 **does not overwrite `MyProject/check.lean`**. Successfully proven theorems are saved as `case_runs/<case>/check.lean` and also in the experiment's own combined `check.lean` after independent Lean checks. Publishing to `MyProject/check.lean` is opt-in:

```bash
python run_original_five_stage3_2.py --publish-combined-check
```

Do not turn publishing on/off midway through a resumed run.

## When a transient API request exhausts retries

The program prints the exact run directory and a resume command similar to:

```bash
python run_original_five_stage3_2.py --resume "/Users/nekurill/Desktop/year4/FYP/parser/runs/evaluations/opus_only_five_stage3_2/<timestamp>"
```

The resume path is the **run directory**, not the `summary.json` file. Resume can be issued repeatedly after later transient network failures. Leave the original run directory and request ledger intact. A resume does not reset the model's logical 35-request cap or 3/4 per-case proof budgets. `--max-api-retries 0` disables outer retries for debugging; the default is 2.

A paused run has `run_status: paused`, and is **not** a completed five-case evaluation. Once resumed and all selected cases complete, `run_status` becomes `completed`.

## Comparing against earlier experiments

After a full five-case Stage 3.2 run has completed:

```bash
python compare_stage3_2_results.py
```

It reads saved full Stage 2.1, Stage 3, Stage 3.1 and Stage 3.2 summaries. Specific summary paths can be supplied with `--stage2_1`, `--stage3`, `--stage3_1` and `--stage3_2`. A one-case Stage 3.2 run is rejected for five-case comparison. Runs with API infrastructure errors are explicitly flagged rather than treated as five completed theorem tests.

## Results and integrity

```
runs/evaluations/opus_only_five_stage3_2/<timestamp>/
  run_manifest.json               # immutable scope/model/fixture hashes and settings
  run_state.json                  # running / paused / completed and resume command
  opus_request_ledger.json        # logical requests + physical outer attempts + response hashes
  full_console_transcript.txt     # appended across resumes
  summary.json / summary.csv
  combined_candidate.lean
  check.lean                      # verified combined artifact, if possible
  case_runs/<algorithm>/
    case_report.json
    opus_*_prompt.txt, *_system.txt, *_response.txt, *_api_error.txt
    termination_*_probe_source.lean, *_probe_result.json
    *_structured_diagnostics.json
    controller_events.json
    ...
```

For research accuracy: Opus is stochastic, retries may receive different responses, and one run per stage is descriptive only. Differential testing on finite inputs does not establish formal Python–Lean semantic equivalence. `trace_state` is diagnostic only. All successful theorem claims require Lean checking the **unmodified final candidate** and a separate final recheck.
