module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/conditions-shown-through-absolute-values.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ConditionsShownThroughAbsoluteValues.ADivisorWhoseAbsoluteValueIsPositive

theorem a_divisor_whose_absolute_value_is_positive (c : ℝ) (x : ℝ) (hH3 : 0 < abs (x - c)) :
    (x - c) / (x - c) = 1 := by
  -- 1. algebra, from H3
  have hz1 : x - c ≠ 0 := abs_ne_zero.mp hH3.ne'; field

end Parley.Tests.Elaborator.ConditionsShownThroughAbsoluteValues.ADivisorWhoseAbsoluteValueIsPositive
