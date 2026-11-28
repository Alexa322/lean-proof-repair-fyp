# Selected diagnostics from the recorded benchmark

Run `20261122_032324_955683_51c9cb`, Stage 3.3.16. These excerpts show the proof state at two failures. They are a subset of the recorded diagnostics.

## Factorial correctness, attempt 1

After induction on `n.toNat` and simplification in the zero branch, Lean rejected `rfl`:

```text
case zero
n : ℤ
hn : 0 ≤ n
⊢ factorial n = 1
```

The proof state lacked an equation linking `n.toNat` to zero. In the successor branch, a rewrite using the induction hypothesis also failed because the target no longer contained the expression `factorial n`. None of the four attempts verified the theorem. The function and its termination proof passed.

## Binary-search termination, attempt 3

Lean rejected `rfl` when asked to establish the following equality in both recursive branches. This excerpt omits the midpoint and branch comparisons:

```text
xs : List ℤ
py_head_1 : ℤ
py_tail_2 : List ℤ
⊢ xs = py_head_1 :: py_tail_2
```

The proposed proof relied on a relationship between the original list and the head and tail from the pattern match. The generated proof context contained no equation for that rewrite. Lean also reported unresolved arithmetic obligations. The runner exhausted three termination attempts and did not request a correctness proof.
