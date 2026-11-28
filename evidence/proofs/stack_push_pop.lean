import Mathlib

def stack_push_pop (stack : List Int) (value : Int) : List Int :=
  let pushed : List Int := ([value] ++ stack)
  match pushed with
  | [] =>
    pushed
  | py_head_1 :: py_tail_2 =>
    py_tail_2

theorem stack_push_pop_correct (stack : List Int) (value : Int) :
    stack_push_pop stack value = stack := by
  simp [stack_push_pop]
