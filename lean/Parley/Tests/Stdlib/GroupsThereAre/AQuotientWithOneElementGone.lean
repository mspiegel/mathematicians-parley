module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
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
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/stdlib/groups-there-are.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.GroupsThereAre.AQuotientWithOneElementGone

theorem a_quotient_with_one_element_gone.{u} {G : Type u} [Group G] (R : Set G) (hH2 : R ⊆ (Set.univ : Set G)) (r : G) (hH3 : r ∈ R) :
    (∃ Q : Type u, ∃ _ : Group Q, ∃ q : G → Q, Set.MapsTo q (Set.univ : Set G) (Set.univ : Set Q) ∧ q r = (1 : Q)) := by
  -- 1. thm:quotient-group, from H2
  have s1 : ∃ Q : Type u, ∃ _ : Group Q, ∃ q : G → Q, Set.MapsTo q (Set.univ : Set G) (Set.univ : Set Q) ∧ ((((∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), q (g * h) = q g * q h) ∧ (∀ y ∈ (Set.univ : Set Q), ∃ g ∈ (Set.univ : Set G), y = q g)) ∧ (∀ r ∈ R, q r = (1 : Q))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ f : G → K, Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K) → (∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), f (g * h) = f g * f h) ∧ (∀ r ∈ R, f r = (1 : K)) → (∃ k : Q → K, Set.MapsTo k (Set.univ : Set Q) (Set.univ : Set K) ∧ ((∀ g ∈ (Set.univ : Set G), k (q g) = f g) ∧ (∀ y ∈ (Set.univ : Set Q), ∀ z ∈ (Set.univ : Set Q), k (y * z) = k y * k z))))) := by exact (Parley.Items.Stdlib.Groups.thm_quotient_group.{u} (G := G) (R := R) hH2)
  -- 2. obtain Q, i, q from line 1
  obtain ⟨Q, _, q, s2a, ⟨⟨⟨s2b, s2c⟩, s2d⟩, s2e⟩⟩ := s1
  -- 3. instantiate s := r in line 2, from H3
  have s3 : q r = (1 : Q) := by exact (s2d r hH3)
  -- 4. exhibit, from 2, 3
  exact ⟨Q, inferInstance, q, Set.mapsTo_univ _ _, (s2d r hH3)⟩

end Parley.Tests.Stdlib.GroupsThereAre.AQuotientWithOneElementGone
