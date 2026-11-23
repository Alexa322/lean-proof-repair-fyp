# Stage 3.4 — FYP presentation and demonstration plan

**Goal:** demonstrate the research contribution honestly in 5–7 minutes, without paid model calls.

| Time | Segment | Evidence / demonstration |
|---|---|---|
| 0:00–0:45 | Research problem | Show why converting Python behavior into a machine-checkable Lean specification requires more than code generation |
| 0:45–1:45 | Architecture | Original fixed Python → AST translator → Lean definition → Opus termination/correctness proposals → Lean checker → bounded repair routing and audit trail |
| 1:45–3:00 | Positive example | Open `stack_push_pop` or `reverse_acc` from the frozen archive; show the unchanged theorem and final verified `.lean` file. State when deterministic cleanup was required |
| 3:00–4:00 | Honest negative example | Show `factorial` (verified definition, unproved theorem) and/or `binary_search` (termination failure) using original case reports |
| 4:00–5:15 | Quantitative evaluation | 4/5 functions, 3/5 theorems, 14/35 requests, two direct proofs + one cleanup-assisted |
| 5:15–6:30 | Limitations and conclusion | Five-case single run; finite differential tests ≠ semantic equivalence; no causal claim about each repair feature |

## Live compiler demonstration (optional; no Opus API)

In the existing macOS Lean project, run a final archived proof using the installed Lean/Mathlib toolchain:

```bash
cd /Users/nekurill/Desktop/year4/FYP/MyProject
lake env lean ../parser/runs/evaluations/opus_only_five_stage3_3_16/20261122_032324_955683_51c9cb/case_runs/stack_push_pop/VERIFIED_FULL_PIPELINE.lean
```

**Do not claim the live demonstration passed until this command actually exits successfully on your Mac.** The Stage 3.4 extracted report uses saved verification evidence, not a new kernel run. If the original run directory is unavailable, use the original ZIP as a reference and extract the exact `.lean` file (do not generate a new proof).

## Questions to anticipate

**What exactly is formally proved?** The fixed Lean theorem for the generated Lean function, not Python/Lean semantic equivalence.

**Why isn't the score 5/5?** The bounded run failed at two distinct proof stages; those failures are recorded results, not hidden or reclassified successes.

**Who wrote the proofs?** Opus authored mathematical proof content; Lean checked correctness; the controller could mechanically remove a redundant trailing tactic with full recheck.

**Does repair improve success?** This single run demonstrates feedback-guided operation and one cleanup-assisted success. It does not quantify a causal improvement versus a matched no-repair control.

**What is the contribution?** An auditable and bounded translation/proof-checking workflow, explicit separation of definition/termination/theorem outcomes, and reproducible error-based repair records.

## Exit criterion

Stage 3.4 is complete when the evaluation document is accepted for the report, the exact Git commit + evidence archive are cited in the dissertation, and the optional demonstration is tested on the actual machine. No further benchmark optimization is required.
