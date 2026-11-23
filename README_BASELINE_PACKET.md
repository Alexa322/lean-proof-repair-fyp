# Stage 3.3.16 — frozen baseline evidence packet

This packet contains:
- `FYP_STAGE316_METHODOLOGY_RESULTS.md`: research-ready methodology, results, provenance, limitations, and next experiment protocol.
- `verify_stage316_baseline.py`: **offline** evidence integrity and saved-verdict checks for the original run `20261122_032324_955683_51c9cb`.

Run from the `parser` directory (your virtual environment is already activated):

```bash
unzip -o ~/Downloads/fyp_stage316_baseline_packet.zip -d .
python verify_stage316_baseline.py \
  runs/evaluations/opus_only_five_stage3_3_16/20261122_032324_955683_51c9cb
```

Or if your evidence is only available as a ZIP:

```bash
python verify_stage316_baseline.py ~/Downloads/20261122_032324_955683_51c9cb.zip
```

The script writes `stage316_baseline_verification.json` to the current directory and **does not** call Opus, run Lean, or modify sources. It verifies archived files and *recorded* Lean check verdicts; it is not a substitute for independently running Lean again.

Preserve the ZIP separately from Git-tracked source files. Before committing any files, inspect `git status` for secrets, model prompts or bulky generated outputs. If you choose to tag the source snapshot, check that required Stage 3.3.12–3.3.16 versioned dependencies are included and ignored run folders are not accidentally added.
