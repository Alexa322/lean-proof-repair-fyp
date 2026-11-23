# Stage 3.4 — evaluation packet

This packet starts Stage 3.4 without modifying the frozen Stage 3.3.16 implementation or running Claude Opus.

## Files

- `STAGE3_4_FINAL_EVALUATION.md` — new evaluation chapter / research findings from the original five-case archive
- `STAGE3_4_CASE_METRICS.csv` — case-level outcome, request, time, differential and audit metrics
- `STAGE3_4_SUMMARY.json` — totals and source provenance
- `STAGE3_4_DEMO_PLAN.md` — 5–7 minute final demonstration plan
- `stage34_extract_results.py` — read-only, SHA-pinned offline results extractor

## Install into Git repository

Copy the *stage34* directory from the ZIP into the current `parser` Git repository. Existing Stage 3.3 code is unchanged.

```bash
cd /Users/nekurill/Desktop/year4/FYP/parser
unzip -o ~/Downloads/fyp_stage3_4_evaluation_packet.zip -d .
```

No experiment run is required. To independently regenerate the CSV and JSON (only if the original five-case ZIP is available locally):

```bash
python stage34/stage34_extract_results.py ~/Downloads/20261122_032324_955683_51c9cb.zip --outdir stage34
```

This command checks the original ZIP SHA-256, request ledger, per-case budgets, case verdicts, final structured saved diagnostics, and aggregate totals. It does **not** call Opus, compile Lean, or change benchmark code. A hash mismatch is an error, not a permission to relax integrity checks.

## Commit Stage 3.4 documents

```bash
GIT_PAGER=cat git status --short
GIT_PAGER=cat git diff --stat
GIT_PAGER=cat git add stage34
GIT_PAGER=cat git diff --cached --stat
GIT_PAGER=cat git -c core.whitespace=-blank-at-eol diff --cached --check
git commit -m "Add Stage 3.4 final evaluation and demo plan"
git push origin main
```

Do not stage `.env`, `.venv`, project credentials, or the full original run ZIP. Preserve the run ZIP separately as research evidence.

## Scope and stop rule

The official benchmark remains Stage 3.3.16: **4/5 functions and 3/5 fixed correctness theorems verified**. Stages 3.3.17–3.3.31 are exploratory only. Stage 3.4 is a reporting and reproducibility milestone—not another proof-generation stage.
