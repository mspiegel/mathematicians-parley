module

public import Functions
public import Mathlib.Algebra.Group.Defs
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-composition-under-a-binder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ACompositionUnderABinder.AProductOfTwoElements

theorem a_product_of_two_elements {S : Type*} [Group S] (hH2 : ∃ j : S → ℤ → ℤ, Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), j (g * h) = LeanBridges.Functions.heldTo ((j g) ∘ (j h)) (Set.univ : Set ℤ))) :
    (∃ j : S → ℤ → ℤ, Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), j (h * g) = LeanBridges.Functions.heldTo ((j h) ∘ (j g)) (Set.univ : Set ℤ))) := by
  -- 1. obtain j from H2
  obtain ⟨j, s1a, s1b⟩ := hH2
  -- 2. proof
  have s2 : ∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), j (h * g) = LeanBridges.Functions.heldTo ((j h) ∘ (j g)) (Set.univ : Set ℤ) := by
    intro g hK1
    intro h hK2
    -- 2.1. instantiate g := h, h := g in line 1, from K1, K2
    exact (s1b h (Set.mem_univ _) g (Set.mem_univ _))
  -- 3. exhibit, from 1, 2
  exact ⟨j, s1a, s2⟩

end Parley.Tests.Elaborator.ACompositionUnderABinder.AProductOfTwoElements
