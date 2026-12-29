module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupAlgebra.AnExponentThatDivides

theorem an_exponent_that_divides {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (n : ℤ) (hA1 : ∃ m : ℤ, (m : ℚ) = (n : ℚ) / 2) :
    a ^ (Classical.choose hA1 : ℤ) * a * (a ^ (Classical.choose hA1 : ℤ) * a)⁻¹ = (1 : G) := by
  -- 1. group algebra, from A1
  group_words

end Parley.Tests.Elaborator.GroupAlgebra.AnExponentThatDivides
