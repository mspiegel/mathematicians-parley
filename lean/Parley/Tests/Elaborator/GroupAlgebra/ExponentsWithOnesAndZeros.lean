module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupAlgebra.ExponentsWithOnesAndZeros

theorem exponents_with_ones_and_zeros {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (n : ℤ) :
    a * a ^ (1 : ℤ) * b ^ n = a ^ (2 * 1 : ℤ) * b ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ n := by
  -- 1. group algebra
  refine (show a * a ^ (1 : ℤ) * b ^ n = a ^ (2 * 1 : ℤ) * b ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ n ↔ a * a ^ (1 : ℤ) * b ^ n = a ^ (2 : ℤ) * b ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ n by simp only [mul_one]).mpr ?_
  group_words

end Parley.Tests.Elaborator.GroupAlgebra.ExponentsWithOnesAndZeros
