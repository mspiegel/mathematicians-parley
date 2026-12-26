module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-condition-met-without-a-zero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AConditionMetWithoutAZero.AValueInAnInterval

theorem a_value_in_an_interval (p : ℝ) (y : ℝ) (k : ℝ → ℝ) (hH4 : ∀ x ∈ (Set.Icc (0 : ℝ) p : Set ℝ), k x < 1) (hH5 : y + 0 ∈ (Set.Icc (0 : ℝ) p : Set ℝ)) :
    k y < 1 := by
  -- 1. instantiate x := y in H4, from H5
  exact (hH4 y (by simpa only [add_zero] using hH5))

end Parley.Tests.Elaborator.AConditionMetWithoutAZero.AValueInAnInterval
