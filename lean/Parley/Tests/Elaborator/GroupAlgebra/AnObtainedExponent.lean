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
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupAlgebra.AnObtainedExponent

theorem an_obtained_exponent {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (hA1 : ∃ n : ℤ, a ^ n = (1 : G)) :
    (∃ n : ℤ, a ^ (n + 1) = a) := by
  -- 1. obtain n from A1
  obtain ⟨n, s1⟩ := hA1
  -- 2. group algebra, from 1
  have s2 : a ^ (n + 1) = a := LeanBridges.Groups.multiplied_equation (1 : G) a s1 (by group_words) (by group_words)
  -- 3. exhibit, from 2
  exact ⟨n, s2⟩

end Parley.Tests.Elaborator.GroupAlgebra.AnObtainedExponent
