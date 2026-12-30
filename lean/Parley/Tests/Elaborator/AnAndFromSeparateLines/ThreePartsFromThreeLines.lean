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
public import Parley.Tests.Elaborator.AnAndFromSeparateLines.ASumOfThree

/-! Written from tests/elaborator/an-and-from-separate-lines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnAndFromSeparateLines.ThreePartsFromThreeLines

theorem three_parts_from_three_lines (x : ℝ) (y : ℝ) (z : ℝ) (hH4 : x > 0) (hH5 : y > 0) (hH6 : z > 0) :
    x + y + z > 0 := by
  -- 1. lem:a-sum-of-three, from H4, H5, H6
  exact (Parley.Tests.Elaborator.AnAndFromSeparateLines.ASumOfThree.a_sum_of_three (x := x) (y := y) (z := z) ⟨⟨hH4, hH5⟩, hH6⟩)

end Parley.Tests.Elaborator.AnAndFromSeparateLines.ThreePartsFromThreeLines
