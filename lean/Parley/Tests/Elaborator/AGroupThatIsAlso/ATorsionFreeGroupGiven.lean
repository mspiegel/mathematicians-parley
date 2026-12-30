module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-group-that-is-also.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AGroupThatIsAlso.ATorsionFreeGroupGiven

theorem a_torsion_free_group_given.{u} {G : Type u} [Group G] (u : G) (hH2 : u ∈ (Set.univ : Set G)) (hH3 : ¬ u = (1 : G)) (hH4 : ∀ g ∈ (Set.univ : Set G), ∀ n : ℤ, 0 < n → g ^ n = (1 : G) → g = (1 : G)) :
    (∃ P : Type u, ∃ _ : Group P, (∀ g ∈ (Set.univ : Set P), ∀ n : ℤ, 0 < n → g ^ n = (1 : P) → g = (1 : P)) ∧ (∃ g ∈ (Set.univ : Set P), ¬ g = (1 : P))) := by
  -- 1. exhibit, from H2, H3
  have s1 : ∃ g ∈ (Set.univ : Set G), ¬ g = (1 : G) := ⟨u, Set.mem_univ _, hH3⟩
  -- 2. exhibit, from H1, H4, 1
  exact ⟨G, inferInstance, ⟨hH4, s1⟩⟩

end Parley.Tests.Elaborator.AGroupThatIsAlso.ATorsionFreeGroupGiven
