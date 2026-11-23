# FYP experimental methodology and results — frozen Stage 3.3.16 baseline

**Experiment ID:** `20261122_032324_955683_51c9cb`  
**System under test:** Python AST → Lean 4 + Mathlib translation; Opus-authored termination and correctness proofs; compiler-feedback-guided repair  
**Controller version:** 3.3.16  
**Model identifier recorded by runner:** `claude-opus-5-5`  
**Evidence:** uploaded original five-case run ZIP, the run's summary/manifest/request ledger, per-case reports, saved responses, Lean diagnostics, and final proof files.

## 1. Research objective

The evaluation asks whether a bounded LLM-guided proof-synthesis pipeline can generate proofs of fixed correctness theorems for Lean translations of five Python programs, using actual Lean compiler feedback to guide repair. The evaluation separately measures (a) successful Lean function definition and termination, and (b) successful verification of the full fixed correctness theorem. These are not interchangeable outcomes.

## 2. Fixed experimental design

The five frozen benchmark cases were `factorial`, `reverse_acc`, `maximum_acc`, `stack_push_pop`, and `binary_search`. Each case used a fixed original Python program and an immutable Lean theorem statement; the translation and theorem were not adjusted to make a proof easier. The runner first translated the Python code into Lean; if a termination obligation could not be resolved by Lean, the model could submit up to **three** termination proposals. Once the Lean definition was accepted, the model could make up to **four** correctness-proof proposals for the corresponding fixed theorem. The global ceiling was **35 logical Opus requests** across the five cases.

The system recorded each Opus prompt/response, request status and retry accounting, proof-candidate Lean files, structured compiler diagnostics, controller decisions, and final independent Lean-check records. Targeted/localized repair could edit only an identified proof region; rejected responses and all Lean failures remained in the audit trail. The runner could remove a redundant trailing tactic under a deterministic cleanup rule, followed by full Lean rechecking. The controller was not permitted to change source programs or theorem statements, inject a prepared mathematical proof, or accept `sorry`, `admit`, or axiom-based proof placeholders.

For this experiment, all five cases ran under the **same Stage 3.3.16 version**, with no mid-run modification. Results from earlier focused runs of other versions are background investigations, not part of this controlled five-case numerator or denominator.

## 3. Primary outcomes

| Case | Lean function / termination | Fixed correctness theorem | Termination Opus calls | Correctness Opus calls | Total calls | Provenance of successful proof |
|---|---|---|---:|---:|---:|---|
| `factorial` | Verified | Not verified | 1 | 4 | 5 | — |
| `reverse_acc` | Verified | **Verified** | 0 | 1 | 1 | Opus proof + deterministic removal of redundant final tactic |
| `maximum_acc` | Verified | **Verified** | 0 | 4 | 4 | Complete Opus proof accepted directly |
| `stack_push_pop` | Verified | **Verified** | 0 | 1 | 1 | Complete Opus proof accepted directly |
| `binary_search` | Not verified | Not attempted | 3 | 0 | 3 | — |
| **Total** | **4/5** | **3/5** | **4** | **10** | **14** | **2 direct + 1 cleanup-assisted** |

**Primary observed correctness success rate: 3/5 (60%).** This is a descriptive result for one five-case run; it is not an estimate of population-wide model accuracy. The run completed all five cases and consumed **14 of 35** permitted logical requests. All 14 requests completed, with no recorded retries, transport failures, or interrupted cases.

The independently checked final Lean files for the three successful cases had zero recorded errors. A combined Lean compilation containing precisely those three verified definitions/theorems also passed. Failed cases were not silently included as proved.

## 4. Successful proof paths

**`reverse_acc`.** Lean accepted the translated structurally recursive function without a termination request. Opus generated a structurally appropriate proof by induction on the input list while generalizing the accumulator. The first full candidate contained an unnecessary final simplification tactic and produced `No goals to be solved`. The controller removed only this redundant suffix, compiled the entire theorem again, and independently verified the final file. Therefore the correct attribution is **Opus proof plus deterministic cleanup**, not an unmodified first-response success.

**`maximum_acc`.** Lean accepted the translated function without a termination request. The first proof proposals failed; one localized response contained `sorry` and was explicitly rejected before Lean checking. The fourth correctness request produced a valid full proof involving induction over the list, generalized accumulator, and separate maximum-comparison branches. The final proof is Opus-authored and independently Lean-verified. The rejected intermediate placeholder is disclosed and was not used in any successful proof.

**`stack_push_pop`.** The translated function was immediately accepted, and Opus's first correctness proof reduced the fixed theorem with simplification of the definition. The complete model response passed Lean directly, with no cleanup or repair.

## 5. Failure modes

**`factorial`: proof induction alignment.** A valid termination proof was obtained on the first termination request using a measure over integer magnitude. However, all four correctness attempts failed. Model-generated induction over `n.toNat` did not consistently establish the relationship between the fixed integer parameter `n` and the induction index. Compiler diagnostics included a base-case equality that was not justified, misaligned induction hypotheses, type mismatches, failed rewrites, and arithmetic obligations. One localized candidate also caused a heartbeat timeout. The final correctness theorem was not accepted.

**`binary_search`: termination obligations.** All three termination attempts failed. The attempted proofs struggled with tactic scope, missing explicit relationships between the matched original list and generated `head`/`tail` variables, and integer floor-division arithmetic. The final attempted source/pattern equality proof by `rfl` failed, leaving additional arithmetic obligations. Because Lean did not accept the terminating function, no correctness request was made. Earlier manually modified diagnostic proofs are excluded from official proof success counts.

## 6. Controls, integrity, and limitations

The run manifest and SHA-256 checks confirm that each archived Python source and fixed theorem matched the recorded original fixture hashes. The request ledger contains 14 distinct completed logical requests; all per-case and global budget constraints were respected. The run was marked complete and comparable as a single full-five experiment. The archive's `check.lean`/`independent_final_check.lean` pairs were byte-identical for the successful cases, and their saved structured diagnostics showed zero errors.

Crucially, **a Lean-verified theorem is a theorem about the generated Lean function**, not a formal proof that the Python function and Lean function are semantically equivalent. Differential testing passed four examples for `factorial`, four for `reverse_acc`, three for `maximum_acc`, and three for `stack_push_pop`; binary search had no differential result because function termination was not verified. These examples cannot prove equivalence. The AST semantic audit reported conservative indexing/slicing risks (0 for factorial, 1 for reverse_acc, 2 for maximum_acc, 0 for stack_push_pop, and 4 for binary_search); an audit with zero warnings does not prove semantic correctness.

This was a **single** stochastic model run with **five** hand-selected fixed cases; there were no replicated full-five trials, confidence intervals, matched baseline-controller comparisons, or held-out benchmarks. The reported 60% must therefore remain descriptive. There is evidence of direct generation and of one cleanup-assisted success. This experiment does **not** independently establish the effectiveness of any particular feedback feature, because successful cases did not necessarily use that feature and other variables were not experimentally isolated.

**Audit limitation:** This report analyzes archived Lean verification records, but does not itself rerun the specific macOS Lean/Mathlib environment. Re-running the archived final Lean files under the recorded toolchain is a separate reproducibility step.

## 7. Interpretation and future experiment

The system successfully produced three complete Lean-verified fixed correctness theorems within a bounded proof-generation budget, and separately obtained one additional verified function that remained unproved at the theorem level. Failures reveal two research-relevant bottlenecks: aligning induction hypotheses to changing proof contexts and proving termination for list-slice recursion with integer division.

**Next proposed experiment (pre-registration):** Keep Stage 3.3.16 as the frozen baseline. Develop *one* general, theorem-agnostic feedback intervention aimed at proof-state alignment, derived from Lean's actual failed goals rather than generated hints or embedded solutions. Before paid evaluation, validate detection and prompt delivery on archived cases **offline**, verify that benchmark fixtures and call budgets are unchanged, and explicitly identify test cases used during development. Then evaluate the fixed new controller against Stage 3.3.16 on a repeated or genuinely held-out set; do not present improvements on a case used to design the intervention as independent generalization evidence. Record per-case stage, request budgets, full Lean outcomes, direct/cleanup-assisted proof origin, retry metadata, and any rejected placeholder responses.

## Reproducibility checklist

1. Preserve the exact Stage 3.3.16 source and dependencies in Git with a release tag; ensure `runs/`, `.env`, local venv files, API credentials and temporary proofs remain excluded from source commits.
2. Keep the original full-five run ZIP and its SHA-256 in an evidence location separate from tracked source code. ZIP SHA-256 recorded here: `982947b90ed521ad561de45f42b743748676fc6d09f2edb7ca92cedc2fe5b3be`.
3. Run the enclosed **offline archive verifier** on the original ZIP or its extracted run folder; save the emitted JSON alongside the evidence.
4. Save the actual Lean 4 / Mathlib version identifiers, operating system, and model request configuration from the experiment environment before claiming reproducibility in a fresh environment.
5. For stronger replication, rerun only under a declared and fixed controller/toolchain setup; a new stochastic model run is **not** an exact deterministic replay of the original outputs.

---

*Source of facts: the original five-case Stage 3.3.16 run archive and the detailed Stage 3.3.16 full-five review. Analytical interpretations and next-experiment recommendations are explicitly marked as such.*
