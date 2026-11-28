import Mathlib

def reverse_acc (xs : List Int) (acc : List Int) : List Int :=
  match xs with
  | [] =>
    acc
  | py_head_1 :: py_tail_2 =>
    reverse_acc (py_tail_2) (([py_head_1] ++ acc))

theorem reverse_acc_correct (xs acc : List Int) :
    reverse_acc xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [reverse_acc]
  | cons head tail ih =>
    simp [reverse_acc]
    rw [ih]
