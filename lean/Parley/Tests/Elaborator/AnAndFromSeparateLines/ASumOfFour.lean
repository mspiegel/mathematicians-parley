module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/an-and-from-separate-lines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnAndFromSeparateLines.ASumOfFour

lemma a_sum_of_four (x : ℝ) (y : ℝ) (z : ℝ) (w : ℝ) (hH5 : ((x > 0 ∧ y > 0) ∧ z > 0) ∧ w > 0) :
    x + y + z + w > 0 := by
  -- 1. inequalities, from H5
  linarith only [hH5.1.1.1, hH5.1.1.2, hH5.1.2, hH5.2]

end Parley.Tests.Elaborator.AnAndFromSeparateLines.ASumOfFour
