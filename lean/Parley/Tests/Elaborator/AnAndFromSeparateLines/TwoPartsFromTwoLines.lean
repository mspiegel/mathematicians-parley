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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Tests.Elaborator.AnAndFromSeparateLines.ASumOfTwo

/-! Written from tests/elaborator/an-and-from-separate-lines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnAndFromSeparateLines.TwoPartsFromTwoLines

theorem two_parts_from_two_lines (x : ℝ) (y : ℝ) (hH3 : x > 0) (hH4 : y > 0) :
    x + y > 0 := by
  -- 1. lem:a-sum-of-two, from H3, H4
  exact (Parley.Tests.Elaborator.AnAndFromSeparateLines.ASumOfTwo.a_sum_of_two (x := x) (y := y) ⟨hH3, hH4⟩)

end Parley.Tests.Elaborator.AnAndFromSeparateLines.TwoPartsFromTwoLines
