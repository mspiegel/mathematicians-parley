module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/divisors-not-zero-by-their-factors.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.DivisorsNotZeroByTheirFactors.ADivisorWithAFactorOne

theorem a_divisor_with_a_factor_one (y : ℝ) (z : ℝ) (hH3 : 1 * y ≠ 0) :
    (z - y) / (1 * y) = (z - y) / (1 * y) := by
  -- 1. algebra
  have r79_1 : 1 * y ≠ 0 := by exact hH3
  refine (show (z - y) / (1 * y) = (z - y) / (1 * y) ↔ (z - y) / y = (z - y) / y by simp only [one_mul]).mpr ?_
  have hz1 : y ≠ 0 := right_ne_zero_of_mul r79_1; field

end Parley.Tests.Elaborator.DivisorsNotZeroByTheirFactors.ADivisorWithAFactorOne
