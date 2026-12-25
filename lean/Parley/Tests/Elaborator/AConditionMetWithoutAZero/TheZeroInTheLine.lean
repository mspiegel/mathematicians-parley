module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-condition-met-without-a-zero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AConditionMetWithoutAZero.TheZeroInTheLine

theorem the_zero_in_the_line (k : ℝ → ℝ) (p : ℝ) (y : ℝ) (hH4 : ∀ x : ℝ, abs x < p → k x < 1) (hH5 : abs (y - 0) < p) :
    k y < 1 := by
  -- 1. instantiate x := y in H4, from H5
  exact (hH4 y (by simpa only [sub_zero] using hH5))

end Parley.Tests.Elaborator.AConditionMetWithoutAZero.TheZeroInTheLine
