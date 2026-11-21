# Stage 3.2 macOS path-alias fix — 17 November 2026

## Root cause

On macOS, `/var` is a symlink to `/private/var`.
`OpusJournal.__init__` normalized its root directory with `Path(folder).resolve()`,
while `OpusJournal.ask` left `case_folder` unnormalized. Subsequently,
`(case_folder / response_filename).relative_to(self.folder)` raised `ValueError`
*before* calling Opus. That caused the two `test_stage3_2` timeout/resume
integration tests to fail with `execution_error` / `PA.calls == 0`.

## Code change

In `stage32_transport.py`, normalize `case_folder` via
`Path(case_folder).resolve()` before calculating the journal-relative response
path. Canonicalize both operands; keep the ledger's saved response filename
relative to the run root. This handles macOS `/var` and `/private/var`, plus
other symlinked temporary directories. It does not modify the Opus prompts,
proof budget, Lean theorem statements, timeout classification, or model API.

## Install (from parser/ with existing venv active)

```bash
unzip -o ~/Downloads/fyp_stage3_2_macos_path_fix.zip
```

The ZIP contains `stage32_transport.py` (fixed), `test_stage3_2.py` (hotfix
integration tests + path-alias regression), and this README. The extraction
will update those two files only.

## Verify

```bash
python -m unittest -v test_stage3_2 test_stage3_1 test_stage3_localized test_stage2_1 test_stage2_1_python_shape test_stage2_diagnostics test_reliability_upgrade
```

Expected: `Ran 137 tests`, `OK`.

Then run the focused live experiment:

```bash
python run_original_five_stage3_2.py --case reverse_acc
```

Do not attribute offline test success to a live Lean proof or Opus API call.
The tests were run in the assistant's Linux-based packaging environment,
including a directory-symlink simulation of the macOS path mismatch.
