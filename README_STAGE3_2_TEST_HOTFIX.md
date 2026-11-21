# Stage 3.2 — isolated test hotfix (November 17, 2026)

## Why this patch exists
The Mac test transcript shows 134 successes and two failures, both in mocked timeout/resume integration tests:
- `RunnerTests.test_run_case_api_timeout_status_and_resume_report`: received `execution_error` rather than `paused_api_error`.
- `FullCLIResumeTests.test_actual_main_pauses_then_resumes_and_publishes_only_run_file`: the fake Opus API was never called (`PA.calls == 0`).

This shows the test's pre-API setup failed. The old test redirected and discarded the runner output, obscuring the underlying exception. The exact cause on the Mac cannot be inferred from the assertions alone.

## Scope
This ZIP replaces **only** `test_stage3_2.py`. It does not change any benchmark runner, prompt, source program, theorem, budget, Lean logic, or API-call policy.

The two affected tests now use a lightweight stub of `semantic_guard` so they test the transport/resume layer independently of the installed semantic-audit implementation. Semantic auditing is already tested separately by `test_reliability_upgrade`. If some *other* pre-API dependency fails, the failed assertion now includes the captured console output and Python traceback, rather than hiding it.

## Install
From your existing `parser/` directory and active virtual environment:

```sh
unzip -o ~/Downloads/fyp_stage3_2_test_hotfix.zip
python -m unittest -v test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

Expected (tested on the packaged environment): `Ran 136 tests`, `OK`.

## Then run the focused live experiment

```sh
python run_original_five_stage3_2.py --case reverse_acc
```

The offline tests do not verify live Opus or Lean integration. If tests still fail, share the new traceback; the revised assertion will now contain the failure details.
