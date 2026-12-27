module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/an-image-of-no-members.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnImageOfNoMembers.AnImageOfNoMembers

theorem an_image_of_no_members {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (W : Set β) (f : α → β) (hH3 : Set.MapsTo f X W) :
    (f '' (X ∩ ∅)).Finite ∧ ((f '' (X ∩ ∅)).ncard : ℤ) ≤ ((∅ : Set β).ncard : ℤ) := by
  -- 1. mun:empty-subset
  have s1 : ∅ ⊆ X := by exact (Parley.Items.Stdlib.Sets.mun_empty_subset (X := X))
  -- 2. proof
  have s2 : ∀ u ∈ f '' (X ∩ ∅), u ∈ (∅ : Set β) := by
    intro u hK1
    -- 2.1. obtain s: def:image Y := ∅, from K1, 1
    obtain ⟨s, s2_1a, s2_1b⟩ := ((Parley.Items.Stdlib.Functions.def_image (X := X) (Y := ∅) (f := f) (u := u) (W := Set.univ) s1 (Set.mapsTo_univ _ _))).mp hK1
    -- 2.2. inspection
    have s2_2 : ¬ s ∈ (∅ : Set α) := Set.notMem_empty _
    exact absurd s2_1a s2_2
  -- 3. def:subset, from 2
  have s3 : f '' (X ∩ ∅) ⊆ ∅ := ((Parley.Items.Stdlib.Sets.def_subset (X := f '' (X ∩ ∅)) (Y := ∅))).mpr s2
  -- 4. mun:subset-empty, from 3
  have s4 : f '' (X ∩ ∅) = ∅ := by exact ((Parley.Items.Stdlib.Sets.mun_subset_empty (Y := f '' (X ∩ ∅)))).mp s3
  -- 5. mun:card-empty
  have s5 : ((∅ : Set α).ncard : ℤ) = 0 := by exact Parley.Items.Stdlib.Counting.mun_card_empty
  -- 6. mun:card-finite m := 0, from 5
  have s6 : (∅ : Set α).Finite := by exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := ∅) (m := (0 : ℤ)) (by norm_num) (by (have hyp := s5; rw [← Set.Finite.cast_ncard_eq (Set.finite_empty)]; exact_mod_cast hyp)))
  -- 7. substitute f[∅] = ∅ (line 4) into line 6
  have s7 : (f '' (X ∩ ∅)).Finite := Eq.subst (motive := (fun t : Set β => t.Finite)) s4.symm Set.finite_empty
  -- 8. substitute f[∅] = ∅ (line 4)
  have s8 : ((f '' (X ∩ ∅)).ncard : ℤ) = ((∅ : Set β).ncard : ℤ) := congrArg (fun t : Set β => (t.ncard : ℤ)) s4
  -- 9. inequalities
  have r47_1 : 0 ≤ ((∅ : Set α).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := ∅) s6)
  have s9 : ((f '' (X ∩ ∅)).ncard : ℤ) ≤ ((∅ : Set β).ncard : ℤ) := by linarith only [s8]
  -- 10. join 7, 9
  have s10a : (f '' (X ∩ ∅)).Finite := s7
  have s10b : ((f '' (X ∩ ∅)).ncard : ℤ) ≤ ((∅ : Set β).ncard : ℤ) := s9
  exact ⟨s10a, s10b⟩

end Parley.Tests.Elaborator.AnImageOfNoMembers.AnImageOfNoMembers
