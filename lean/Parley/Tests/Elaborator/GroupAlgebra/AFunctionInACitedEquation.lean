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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupAlgebra.AFunctionInACitedEquation

theorem a_function_in_a_cited_equation {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (m : ℤ) (p : ℤ → G) (hD2 : ∀ n : ℤ, p n = a ^ n) (hA1 : p m * b = b * (a * a)) :
    a * a ^ m * b = a * b * a ^ (2 : ℤ) := by
  set! h : G := a * a with hD1
  change p m * b = b * h at hA1
  -- 1. group algebra, from A1, D1, D2
  have e1 := hA1
  simp only [hD1] at e1
  push_cast at e1
  rw [hD2 _] at e1
  exact LeanBridges.Groups.multiplied_equation a (1 : G) e1 (by group_words) (by group_words)

end Parley.Tests.Elaborator.GroupAlgebra.AFunctionInACitedEquation
