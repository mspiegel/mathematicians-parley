module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Groups
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/an-obtained-group.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnObtainedGroup.AQuotientOfAnObtainedGroup

theorem a_quotient_of_an_obtained_group.{u} (hH1 : ∃ F : Type u, ∃ _ : Group F, ∃ c ∈ (Set.univ : Set F), c * c = c * c * c) :
    (∃ P : Type u, ∃ _ : Group P, ∃ a ∈ (Set.univ : Set P), a * a = (1 : P)) := by
  -- 1. obtain F, i, c from H1
  obtain ⟨F, _, c, s1a, s1b⟩ := hH1
  -- 2. axi:group-closed a := c, b := c, from 1
  have s2 : c * c ∈ (Set.univ : Set F) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := F) (a := c) (b := c) (Set.mem_univ _) (Set.mem_univ _))
  set! R : Set F := ({c * c, c} : Set F) with hD1
  have hD1_finite : R.Finite := by rw [hD1]; exact Set.toFinite _
  -- 3. mun:pair-subset, from 1, 2
  have s3 : ({c * c, c} : Set F) ⊆ (Set.univ : Set F) := by exact (Parley.Items.Stdlib.Sets.mun_pair_subset (X := (Set.univ : Set F)) (a := c * c) (b := c) (Set.mem_univ _) (Set.mem_univ _))
  -- 4. substitute {c·c, c} = R (D1) into line 3
  have s4 : R ⊆ (Set.univ : Set F) := Eq.subst (motive := (fun t : Set F => t ∈ 𝒫 (Set.univ : Set F))) hD1.symm s3
  -- 5. thm:quotient-group G := F, from 4
  have s5 : ∃ P : Type u, ∃ _ : Group P, ∃ q : F → P, Set.MapsTo q (Set.univ : Set F) (Set.univ : Set P) ∧ ((((∀ g ∈ (Set.univ : Set F), ∀ h ∈ (Set.univ : Set F), q (g * h) = q g * q h) ∧ (∀ y ∈ (Set.univ : Set P), ∃ g ∈ (Set.univ : Set F), y = q g)) ∧ (∀ r ∈ R, q r = (1 : P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ f : F → K, Set.MapsTo f (Set.univ : Set F) (Set.univ : Set K) → (∀ g ∈ (Set.univ : Set F), ∀ h ∈ (Set.univ : Set F), f (g * h) = f g * f h) ∧ (∀ r ∈ R, f r = (1 : K)) → (∃ k : P → K, Set.MapsTo k (Set.univ : Set P) (Set.univ : Set K) ∧ ((∀ g ∈ (Set.univ : Set F), k (q g) = f g) ∧ (∀ y ∈ (Set.univ : Set P), ∀ z ∈ (Set.univ : Set P), k (y * z) = k y * k z))))) := by exact (Parley.Items.Stdlib.Groups.thm_quotient_group.{u} (G := F) (R := R) s4)
  -- 6. obtain P, e, q from line 5
  obtain ⟨P, _, q, s6a, ⟨⟨⟨s6b, s6c⟩, s6d⟩, s6e⟩⟩ := s5
  -- 7. inspection, from D1
  have s7 : c * c ∈ R := by simp [hD1]
  -- 8. instantiate r := c·c in line 6, from 7
  have s8 : q (c * c) = (1 : P) := by exact (s6d (c * c) s7)
  -- 9. calculation
  have s9 : q c * q c = (1 : P) := by
    calc q c * q c = q (c * c) := by exact (s6b c (Set.mem_univ _) c (Set.mem_univ _)).symm
      _ = (1 : P) := s8
  -- 10. mun:function-value f := q, x := c, from 1
  have s10 : q c ∈ (Set.univ : Set P) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.univ : Set F)) (E := (Set.univ : Set P)) (f := q) (x := c) (Set.mem_univ _) (Set.mapsTo_univ _ _))
  -- 11. exhibit, from 6, 9, 10
  exact ⟨P, inferInstance, q c, Set.mem_univ _, s9⟩

end Parley.Tests.Elaborator.AnObtainedGroup.AQuotientOfAnObtainedGroup
