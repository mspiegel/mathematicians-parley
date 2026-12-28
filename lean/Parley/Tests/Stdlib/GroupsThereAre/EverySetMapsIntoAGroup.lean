module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Small.Defs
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
public import Parley.Items.Stdlib.Groups

/-! Written from tests/stdlib/groups-there-are.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.GroupsThereAre.EverySetMapsIntoAGroup

theorem every_set_maps_into_a_group.{u} {β : Type*} [Nonempty β] [Small.{u} β] (X : Set β) {G : Type u} [Group G] (u : β → G) (hH3 : Set.MapsTo u X (Set.univ : Set G)) :
    (∃ F : Type u, ∃ _ : Group F, ∃ j : β → F, Set.MapsTo j X (Set.univ : Set F) ∧ (∃ h : F → G, Set.MapsTo h (Set.univ : Set F) (Set.univ : Set G) ∧ (∀ x ∈ X, h (j x) = u x))) := by
  -- 1. thm:free-group
  have s1 : ∃ F : Type u, ∃ _ : Group F, ∃ j : β → F, Set.MapsTo j X (Set.univ : Set F) ∧ ((∀ H ∈ 𝒫 (Set.univ : Set F), LeanBridges.Groups.IsSubgroup H ∧ (∀ x ∈ X, j x ∈ H) → H = (Set.univ : Set F)) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ f : β → K, Set.MapsTo f X (Set.univ : Set K) → (∃ h : F → K, Set.MapsTo h (Set.univ : Set F) (Set.univ : Set K) ∧ ((∀ x ∈ X, h (j x) = f x) ∧ (∀ y ∈ (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), h (y * z) = h y * h z))))) := by exact (Parley.Items.Stdlib.Groups.thm_free_group.{u} (X := X))
  -- 2. obtain F, c, j from line 1
  obtain ⟨F, _, j, s2a, ⟨s2b, s2c⟩⟩ := s1
  -- 3. instantiate K := G, i := e, f := u in line 2, from H2, H3
  have s3 : ∃ h : F → G, Set.MapsTo h (Set.univ : Set F) (Set.univ : Set G) ∧ ((∀ x ∈ X, h (j x) = u x) ∧ (∀ y ∈ (Set.univ : Set F), ∀ z ∈ (Set.univ : Set F), h (y * z) = h y * h z)) := by exact (s2c G inferInstance u (Set.mapsTo_univ _ _))
  -- 4. obtain h from line 3
  obtain ⟨h, s4a, ⟨s4b, s4c⟩⟩ := s3
  -- 5. exhibit, from 2, 4
  exact ⟨F, inferInstance, j, Set.mapsTo_univ _ _, h, Set.mapsTo_univ _ _, s4b⟩

end Parley.Tests.Stdlib.GroupsThereAre.EverySetMapsIntoAGroup
