import Mathlib

def maximum_acc (xs : List Int) (current : Int) : Int :=
  match xs with
  | [] =>
    current
  | py_head_1 :: py_tail_2 =>
    if decide (py_head_1 > current) then
      maximum_acc (py_tail_2) (py_head_1)
    else
      maximum_acc (py_tail_2) (current)

theorem maximum_acc_correct (xs : List Int) (current : Int) :
    maximum_acc xs current = xs.foldl (fun m x => max m x) current := by
  induction xs generalizing current with
  | nil => rfl
  | cons head tail ih =>
    simp only [maximum_acc, List.foldl]
    split
    · next h =>
      have h_prop : head > current := by
        simp [decide_eq_true_iff] at h
        exact h
      rw [ih head]
      congr 1
      exact (max_eq_right (Int.le_of_lt h_prop)).symm
    · next h =>
      have h_prop : head ≤ current := by
        simp [decide_eq_false_iff_not, not_lt] at h
        exact h
      rw [ih current]
      congr 1
      exact (max_eq_left h_prop).symm
