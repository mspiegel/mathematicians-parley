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
public import Parley.Tests.Elaborator.AnAndFromSeparateLines.ASumOfFour

/-! Written from tests/elaborator/an-and-from-separate-lines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnAndFromSeparateLines.FourPartsFromFourLines

theorem four_parts_from_four_lines (x : ℝ) (y : ℝ) (z : ℝ) (w : ℝ) (hH5 : x > 0) (hH6 : y > 0) (hH7 : z > 0) (hH8 : w > 0) :
    x + y + z + w > 0 := by
  -- 1. lem:a-sum-of-four, from H5, H6, H7, H8
  exact (Parley.Tests.Elaborator.AnAndFromSeparateLines.ASumOfFour.a_sum_of_four (x := x) (y := y) (z := z) (w := w) ⟨⟨⟨hH5, hH6⟩, hH7⟩, hH8⟩)

end Parley.Tests.Elaborator.AnAndFromSeparateLines.FourPartsFromFourLines
