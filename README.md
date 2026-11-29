# Python-to-Lean proof repair

This repository reproduces the frozen Stage 3.3.16 evaluation described in the thesis. In the recorded run, Lean accepted four of five translated definitions and three correctness theorems. The run used 14 of 35 permitted logical Opus requests.

## Inspect the recorded results

No installation or model access is required to read these files.

- [Methodology and results](FYP_STAGE316_METHODOLOGY_RESULTS.md) describes the five cases and the proof outcomes.
- [Case metrics](stage34/STAGE3_4_CASE_METRICS.csv), [summary](stage34/STAGE3_4_SUMMARY.json), and [archive audit](stage316_baseline_verification.json) report the recorded results.
- [Saved Lean proofs](evidence/proofs/) contains the original independent-check files for list reversal, maximum, and stack push/pop. They came from the frozen run, including the audited cleanup for list reversal.
- [Diagnostic excerpts](evidence/failure-diagnostics.md) show where factorial correctness and binary-search termination failed.

The [sanitized run ZIP](evidence/20261122_032324_955683_51c9cb-sanitized.zip) contains the original run evidence with local personal paths and macOS metadata removed. Its SHA-256 is `68ed938de185aa35c332057999e842da5957614b6fb89333ec72e832356cb82f`.

Run these commands from the repository root. Confirm the checksum before extracting.

```sh
zipfile=evidence/20261122_032324_955683_51c9cb-sanitized.zip
shasum -a 256 "$zipfile"
```

```sh
audit_dir=$(mktemp -d)
unzip -q "$zipfile" -d "$audit_dir"
run="$audit_dir/20261122_032324_955683_51c9cb"
cat "$run/summary.csv"
less "$run/opus_request_ledger.json"
python3 verify_stage316_baseline.py "$run" --out /tmp/stage316-audit.json
```

Directory mode performs 35 checks on the saved run. ZIP mode of the verifier is reserved for the private original archive, whose checksum is different.

## Recheck the saved proofs without Opus

Install [Elan](https://github.com/leanprover/elan) and use macOS or Linux. From the repository root:

```sh
cd lean-project
lake exe cache get
for proof in reverse_acc maximum_acc stack_push_pop; do
  lake env lean "../evidence/proofs/$proof.lean" || exit 1
done
cd ..
```

The first setup downloads the pinned Lean 4.31.0 toolchain and Mathlib dependencies. The proof checks can then run locally without an API key. They verify propositions about the Lean definitions. The benchmark's finite Python–Lean comparisons do not prove translation equivalence.

## Run Stage 3.3.16 live

Complete the Lean setup above. From the repository root, use Python 3.12 and an Anthropic-compatible account with access to the recorded Opus model:

```sh
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
export LEAN_PROJECT="$PWD/lean-project"
python run_original_five_stage3_3_16.py --help
```

Create a local `.env` file containing `ANTHROPIC_AUTH_TOKEN`. Set `ANTHROPIC_BASE_URL` there if your provider requires a custom endpoint. The recorded model identifier is `claude-opus-5-5`. Set `ANTHROPIC_MODEL` only if you need to select an Opus model or a provider-specific identifier, and disclose any actual model change in comparisons.

```sh
python run_original_five_stage3_3_16.py
```

This makes paid model requests and writes a new run under `runs/evaluations/opus_only_five_stage3_3_16/`. Results can differ from the recorded run. Use `--case factorial` for a smaller, separately scoped run. The five source functions and theorem statements in `benchmark_five_cases/` are hash-locked. The request limits are three termination and four correctness requests per case, with a global ceiling of 35 logical requests.

The benchmark runner manages proofs and Lean diagnostics. `test.py` is its Lean verifier library, and the older-numbered controller modules still imported by the runner are part of the published implementation.
