import Mathlib

def sum_list (xs : List Int) : Int :=
  match xs with
  | [] =>
    0
  | py_head_1 :: py_tail_2 =>
    (py_head_1 + sum_list (py_tail_2))

theorem sum_list_correct (xs : List Int) :
    sum_list xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp [sum_list, List.sum_cons, ih]
