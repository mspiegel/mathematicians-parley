module

public import Groups
public import Mathlib.Algebra.Group.Defs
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
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupAlgebra.ByAnEquation

theorem by_an_equation {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (c : G) (hH4 : c ∈ (Set.univ : Set G)) (hA1 : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) (hA2 : a * c = c * a) :
    a ^ (2 : ℤ) * b * a ^ (2 : ℤ) * a⁻¹ * c * a = b * c := by
  -- 1. group algebra, from A1
  have s1 : a ^ (2 : ℤ) * b = b * a ^ (-2 : ℤ) := LeanBridges.Groups.multiplied_equation b (1 : G) hA1 (by group_words) (by group_words)
  -- 2. calculation
  calc a ^ (2 : ℤ) * b * a ^ (2 : ℤ) * a⁻¹ * c * a = b * a ^ (-2 : ℤ) * a ^ (2 : ℤ) * a⁻¹ * c * a := LeanBridges.Groups.multiplied_equation (1 : G) (a * c * a) s1 (by group_words) (by group_words)
    _ = b * a⁻¹ * c * a := by group_words
    _ = b * c := LeanBridges.Groups.multiplied_equation (b * a⁻¹) (1 : G) (Eq.symm hA2) (by group_words) (by group_words)

end Parley.Tests.Elaborator.GroupAlgebra.ByAnEquation
