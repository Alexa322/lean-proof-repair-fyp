# Stage 3.3 — frozen evaluation baseline

**Frozen on:** 2026-11-23
**Official comparable five-case evaluation:** Stage 3.3.16.
**Verified correctness:** 3/5 (`reverse_acc`, `maximum_acc`, `stack_push_pop`).
**Not verified for correctness:** `factorial`, `binary_search`.

The 3.3.17–3.3.31 runs are exploratory diagnostic evaluations, **not a replacement full-five benchmark**. The latest focused factorial run did not improve the official result.

The active implementation is `run_original_five_stage3_3_16.py` together with its imported dependencies. Validation evidence includes `stage316_baseline_verification.json`, `FYP_STAGE316_METHODOLOGY_RESULTS.md`, `stage316_full_five_console.txt`, and the original Stage 3.3.16 run left under `runs/` (gitignored). The benchmark inputs remain in `benchmark_five_cases/`.

**Offline regression command:**

```bash
python -m unittest -q test_stage3_3_8 test_stage3_3_9 test_stage3_3_10 test_stage3_3_11 test_stage3_3_12 test_stage3_3_13 test_stage3_3_14 test_stage3_3_15 test_stage3_3_16
```

**Archived diagnostic experiments:** 176 top-level files/directories are moved to a *local, external* backup:

```
../parser_stage33_archive_20261123_173208
```

This backup is **not pushed to GitHub**. Preserve it separately if you need an audit trail for later-stage discussion. No proof has been added or modified in this freeze.

**Next step:** Stage 3.4 — FYP evaluation and documentation, not further Stage 3.3.x diagnostic iterations.
