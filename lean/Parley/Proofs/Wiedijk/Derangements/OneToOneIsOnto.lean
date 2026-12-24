module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Derangements.OneToOneImageSize

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.OneToOneIsOnto

lemma one_to_one_is_onto {α : Type*} [Nonempty α] (A : Set α) (hH2 : A.Finite) (f : α → α) (hH3 : Set.MapsTo f A A ∧ Set.InjOn f A) :
    (Set.MapsTo f A A ∧ Set.InjOn f A ∧ Set.SurjOn f A A) := by
  -- 1. mun:subset-self X := A
  have s1 : A ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := A))
  -- 2. lem:one-to-one-image-size, from H2, H3, 1
  have s2 : (f '' (A ∩ A)).encard = ((A.ncard : ℕ) : ℕ∞) := by exact (Parley.Proofs.Wiedijk.Derangements.OneToOneImageSize.one_to_one_image_size (A := A) hH2 (f := f) hH3 (Y := A) s1)
  -- 3. mun:image-within
  have s3 : f '' (A ∩ A) ⊆ A := by exact (Parley.Items.Stdlib.Functions.mun_image_within (X := A) (W := A) (Y := A) (f := f) hH3.1)
  -- 4. mun:card-nat0, from H2
  have s4 : 0 ≤ (A.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := A) hH2)
  -- 5. calculation
  have r208_1 : 0 ≤ (A.ncard : ℤ) := by exact s4
  have s5 : ((A \ f '' (A ∩ A)).ncard : ℤ) = 0 := by
    calc ((A \ f '' (A ∩ A)).ncard : ℤ) = (A.ncard : ℤ) - ((f '' (A ∩ A)).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_difference (X := A) (Y := f '' (A ∩ A)) hH2 s3)
      _ = (A.ncard : ℤ) - (A.ncard : ℤ) := by
          have e_nat : (f '' (A ∩ A)).ncard = A.ncard := by exact_mod_cast s2
          have e_w : ((f '' (A ∩ A)).ncard : ℤ) = (A.ncard : ℤ) := by have h := congrArg (fun x : ℕ => (x : ℤ)) e_nat; push_cast at h ⊢; linear_combination h
          exact congrArg (fun t : ℤ => (A.ncard : ℤ) - t) e_w
      _ = 0 := by ring1
  -- 6. mun:card-zero, from 5
  have s6 : A \ f '' (A ∩ A) = ∅ := by exact (Parley.Items.Stdlib.Counting.mun_card_zero (X := A \ f '' (A ∩ A)) (by (have h := s5; rw [← Set.Finite.cast_ncard_eq (((hH2).subset (fun _ h => h.1) : (A \ f '' (A ∩ A) : Set α).Finite))]; exact_mod_cast h)))
  -- 7. mun:nothing-left-outside, from 6
  have s7 : A ⊆ f '' (A ∩ A) := ((Parley.Items.Stdlib.Sets.mun_nothing_left_outside (X := f '' (A ∩ A)) (Y := A))).mpr s6
  -- 8. proof
  have s8 : ∀ y ∈ A, ∃ x ∈ A, y = f x := by
    intro y hK1
    -- 8.1. mun:in-subset, from K1, 7
    have s8_1 : y ∈ f '' (A ∩ A) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A) (Y := f '' (A ∩ A)) (u := y) s7 hK1)
    -- 8.2. def:image u := y, from 1, 8.1
    exact ((Parley.Items.Stdlib.Functions.def_image (X := A) (Y := A) (f := f) (u := y) (W := A) s1 hH3.1)).mp s8_1
  -- 9. def:onto, from H3, 8
  have s9 : Set.MapsTo f A A ∧ Set.SurjOn f A A := ((Parley.Items.Stdlib.Functions.def_onto (X := A) (Y := A) (f := f) hH3.1)).mpr ⟨hH3.1, s8⟩
  -- 10. def:one-to-one-onto, from H3, 9
  exact ((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := A) (Y := A) (f := f) hH3.1)).mpr ⟨hH3, s9⟩

end Parley.Proofs.Wiedijk.Derangements.OneToOneIsOnto
