# Stage 3.4 — Final Evaluation and Research Results

**Status:** first frozen-baseline evaluation deliverable (no new benchmark run)  
**Reference experiment:** Stage 3.3.16, `20261122_032324_955683_51c9cb`  
**Model identifier in experiment:** `claude-opus-5-5`  
**Evidence provenance:** original five-case run archive; SHA-256 `982947b90ed521ad561de45f42b743748676fc6d09f2edb7ca92cedc2fe5b3be`  
**Post-experiment source freeze:** Git commit `ba644a0` on `main` (reported successful push to `origin/main`)

## 1. Evaluation question

Can a bounded pipeline translate five fixed Python programs into Lean 4 definitions and obtain machine-checked proofs of their **unchanged** correctness theorems, when a language model proposes proofs and a controller uses Lean compiler feedback to guide repair?

The experiment distinguishes three outcomes: (i) Lean accepts the translated function and any required termination argument; (ii) a correctness proof is attempted; and (iii) Lean accepts the entire fixed theorem. A successful Lean theorem establishes a property **of the translated Lean function**. It does *not* alone establish semantic equivalence to the original Python program.

## 2. Protocol and reproducibility controls

- All five original Python programs and theorem headers were frozen: `factorial`, `reverse_acc`, `maximum_acc`, `stack_push_pop`, `binary_search`.
- One consistent controller version (Stage 3.3.16) was used for the complete five-case experiment.
- Claude Opus authored mathematical proof proposals; Lean independently checked them. Controller actions were limited to compiler-evidence-driven routing and constrained mechanical cleanup/rechecking, not supplying a prepared proof.
- Budget: at most **3 termination** proposals and **4 correctness** proposals per case; **35 logical requests** maximum for the benchmark.
- All proposals, failed diagnostics, request records, rejection decisions and final checked Lean files were archived.
- This report derives metrics from the original archive. The accompanying extraction script reads the ZIP and checks stored verdicts; **it does not rerun Lean or call Opus**.

## 3. Primary results

| Benchmark | Function accepted | Correctness theorem accepted | Termination calls | Correctness calls | Total calls | Recorded case elapsed time (s) |
|---|:---:|:---:|---:|---:|---:|---:|
| `factorial` | Yes | No | 1 | 4 | 5 | 1,134.66 |
| `reverse_acc` | Yes | **Yes** | 0 | 1 | 1 | 299.25 |
| `maximum_acc` | Yes | **Yes** | 0 | 4 | 4 | 801.80 |
| `stack_push_pop` | Yes | **Yes** | 0 | 1 | 1 | 278.46 |
| `binary_search` | No | Not attempted | 3 | 0 | 3 | 346.77 |
| **Total** | **4 / 5** | **3 / 5** | **4** | **10** | **14** | **2,860.94*** |

*The final number is the **sum of reported per-case durations**, not a separately measured end-to-end wall-clock duration.*

The primary outcome, **three verified fixed correctness theorems out of five cases (60%)**, describes this single benchmark run only. Four out of five translated functions passed Lean (80%). Of the four cases whose definitions passed, three correctness theorems were proved (3/4); this conditional subset is not a population estimate. The run used 14/35 available logical model requests. The ledger records 14 completed requests, zero transport retries, and zero transport failures.

### Proof attribution and integrity

The three successes do not have identical proof paths:

- **`reverse_acc`**: the Opus-authored proof was accepted **after** the controller removed an unnecessary trailing tactic and checked the entire theorem again. Attribution: *Opus proof + deterministic cleanup*.
- **`maximum_acc`**: a complete Opus-authored proof succeeded at correctness request 4. A separate earlier localized candidate containing `sorry` was rejected and is not part of any verified proof. Attribution: *direct Opus whole-proof acceptance*.
- **`stack_push_pop`**: the first Opus correctness proof passed the full Lean check. Attribution: *direct Opus whole-proof acceptance*.

For all three successful cases, the archive contains final checked Lean sources and structured independent-check diagnostics with **zero recorded errors**. The source freeze and saved records are not a replacement for a fresh independent compiler run in a separate environment.

## 4. Failure analysis

**`factorial` — correctness after successful termination.** Lean accepted the recursive definition after the model's first termination proposal. All four correctness proposals were unsuccessful. Archived failures include incorrect induction structure or alignment between an integer argument and a natural-number induction variable, failed case/rewriting steps and expensive tactic execution. The case establishes a distinction between proving recursive termination and proving an extensional correctness property.

**`binary_search` — blocked before theorem proving.** The three termination proposals did not discharge the obligations. The archived diagnostics point to problematic relationships between list arguments/slices and arithmetic involving integer floor division. The translated definition was not accepted, so no correctness proof was attempted. This is not evidence that its fixed theorem is false; it was **not verified under the bounded protocol**.

## 5. Translation-semantics check (separate from theorem verification)

The benchmark recorded **14 passing differential examples in total** (4 factorial, 4 reverse_acc, 3 maximum_acc, 3 stack_push_pop). No differential result was available for binary_search after its termination failure. These finite tests do not prove Python/Lean equivalence.

The AST audit recorded **7 conservative warnings** across cases: 0 factorial, 1 reverse_acc, 2 maximum_acc, 0 stack_push_pop, 4 binary_search. Warnings concern risks such as list indexing and slicing semantics. They are audit flags, *not* seven confirmed translation defects. Conversely, zero flags does not establish semantic equivalence.

## 6. Interpretation and threats to validity

1. **Sample size and selection.** Five hand-selected tasks and one stochastic full-five run are insufficient to estimate general proof-synthesis accuracy or reliability.
2. **No controlled causal ablation.** This run does not establish that any single repair feature improved performance compared with a matched baseline; in particular, two successes were direct whole-proof outputs and only one required deterministic cleanup.
3. **Toolchain dependence.** Source and saved Lean outputs were archived, but independent reproduction should record the exact Lean, Mathlib, `lake`, operating-system, and package versions.
4. **Semantic gap.** Lean checks the generated Lean specification; translation equivalence with Python remains a separate proof obligation or broader testing question.
5. **Budget and model variance.** Exhausted per-case requests represent a failure under this protocol, not a proof of mathematical impossibility. Later Stage 3.3.17–3.3.31 exploratory runs must not be mixed into the frozen Stage 3.3.16 score.
6. **Evidence scope.** The accompanying script checks archive integrity and recorded compiler outcomes; it cannot newly certify Lean kernel acceptance without executing Lean in the target environment.

## 7. Conclusion

The system demonstrated an end-to-end, bounded **Python AST → Lean translation → Opus-authored proof → Lean verification** workflow on three of five fixed tasks. It also recorded two meaningful failure boundaries: inability to obtain a correctness proof despite verified termination, and inability to establish termination before attempting correctness. The 60% outcome is a transparent small-sample observation, with successful proof provenance and archive-based evidence retained.

**Stage 3.4 completion rule:** finalize the result tables, prepare a 5–7 minute reproducible demonstration, and integrate this analysis into the FYP report. Do **not** add another Stage 3.3.x repair version or rerun paid Opus experiments merely to improve this score. Future controlled comparisons, if pursued at all, belong under an explicitly separate research protocol.

## 8. Source-to-claim traceability

| Claim | Frozen evidence location inside original ZIP |
|---|---|
| Full-five completion, totals, 3/5, 4/5, attribution counts | `summary.json` |
| Fixed cases, model, request budgets | `run_manifest.json` |
| Fourteen completed logical requests | `opus_request_ledger.json` |
| Case outcomes, duration, semantic audit, differential samples | `case_runs/<case>/case_report.json` |
| Machine-recorded final verification for successful cases | `case_runs/<case>/independent_final_check_structured_diagnostics.json` |
| Final proof sources and independent-check snapshot | `case_runs/<case>/check.lean`, `independent_final_check.lean`, `VERIFIED_FULL_PIPELINE.lean` |
| Prior research-context writeup | `FYP_STAGE316_METHODOLOGY_RESULTS.md` from the frozen baseline commit |

**Research reporting note:** This document is an evidence-backed evaluation of a previous experiment, **not** a newly run five-case benchmark or a claim of formally verified Python-to-Lean translation semantics.
