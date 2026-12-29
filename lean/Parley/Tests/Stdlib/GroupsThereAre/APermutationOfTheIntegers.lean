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
public import Parley.Items.Stdlib.Groups

/-! Written from tests/stdlib/groups-there-are.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.GroupsThereAre.APermutationOfTheIntegers

theorem a_permutation_of_the_integers.{u} (σ : ℤ → ℤ) (hH1 : σ ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ)) :
    (∃ S : Type u, ∃ _ : Group S, ∃ j : S → ℤ → ℤ, Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (∃ g ∈ (Set.univ : Set S), j g = σ)) := by
  -- 1. thm:permutation-group
  have s1 : ∃ S : Type u, ∃ _ : Group S, ∃ j : S → ℤ → ℤ, Set.MapsTo j (Set.univ : Set S) (LeanBridges.Functions.permutations (Set.univ : Set ℤ)) ∧ (((∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), j (g * h) = LeanBridges.Functions.heldTo ((j g) ∘ (j h)) (Set.univ : Set ℤ)) ∧ (∀ g ∈ (Set.univ : Set S), ∀ h ∈ (Set.univ : Set S), (∀ x : ℤ, (j g) x = (j h) x) → g = h)) ∧ (∀ σ ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ), ∃ g ∈ (Set.univ : Set S), j g = σ)) := by simpa only [Set.mem_univ, forall_const, true_and] using (Parley.Items.Stdlib.Groups.thm_permutation_group.{u} (X := (Set.univ : Set ℤ)))
  -- 2. obtain S, i, j from line 1
  obtain ⟨S, _, j, s2a, ⟨⟨s2b, s2c⟩, s2d⟩⟩ := s1
  -- 3. instantiate τ := σ in line 2, from H1
  have s3 : ∃ g ∈ (Set.univ : Set S), j g = σ := by exact (s2d σ hH1)
  -- 4. exhibit, from 2, 3
  exact ⟨S, inferInstance, j, s2a, (s2d σ hH1)⟩

end Parley.Tests.Stdlib.GroupsThereAre.APermutationOfTheIntegers
