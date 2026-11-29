module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-join-of-a-line-whole.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AJoinOfALineWhole.AJoinOfALineWhole

theorem a_join_of_a_line_whole (a : ℝ) (b : ℝ) (c : ℝ) (hH4 : a > 0) (hH5 : b > 0 ∧ c > 0) :
    a > 0 ∧ (b > 0 ∧ c > 0) := by
  -- 1. join H4, H5
  have s1a : a > 0 := hH4
  have s1b : b > 0 ∧ c > 0 := hH5
  exact ⟨s1a, ⟨(s1b).1, (s1b).2⟩⟩

end Parley.Tests.Elaborator.AJoinOfALineWhole.AJoinOfALineWhole
