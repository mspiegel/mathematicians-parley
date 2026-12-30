module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.OneToOneImageSize

lemma one_to_one_image_size {α : Type*} [Nonempty α] (A : Set α) (hH2 : A.Finite) (f : α → α) (hH3 : Set.MapsTo f A A ∧ Set.InjOn f A) (Y : Set α) (hH4 : Y ⊆ A) :
    ((f '' (A ∩ Y)).ncard : ℤ) = (Y.ncard : ℤ) := by
  set! h : α → α := fun x : α => f x with hD1
  -- 1. proof
  have s1 : ∀ x ∈ Y, h x ∈ f '' (A ∩ Y) := by
    intro x hK1
    -- 1.1. mun:value-in-image s := x, from H4, K1
    have s1_1 : f x ∈ f '' (A ∩ Y) := by exact (Parley.Items.Stdlib.Functions.mun_value_in_image (X := A) (Y := Y) (f := f) (s := x) (W := A) hH4 hK1 hH3.1)
    -- 1.2. D1, from K1
    have s1_2 : h x = f x := by simp (disch := omega) only [hD1]
    -- 1.3. substitute h(x) = f(x) (line 1.2) into line 1.1
    exact Eq.subst (motive := (fun t : α => t ∈ f '' (A ∩ Y))) s1_2.symm s1_1
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo h Y (f '' (A ∩ Y)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := h) (X := Y) (Y := f '' (A ∩ Y)) s1)
  -- 3. def:one-to-one, from H3
  have s3 : ∀ s ∈ A, ∀ t ∈ A, f s = f t → s = t := by exact (((Parley.Items.Stdlib.Functions.def_one_to_one (X := A) (Y := A) (f := f) hH3.1)).mp hH3).2
  -- 4. proof
  have s4 : ∀ s ∈ Y, ∀ t ∈ Y, h s = h t → s = t := by
    intro s hK2
    intro t hK3
    intro hA1
    -- 4.1. mun:in-subset, from H4, K2
    have s4_1 : s ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := Y) (Y := A) (u := s) hH4 hK2)
    -- 4.2. mun:in-subset, from H4, K3
    have s4_2 : t ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := Y) (Y := A) (u := t) hH4 hK3)
    -- 4.3. calculation
    have r148_1 : s ∈ Y := by exact hK2
    have r148_2 : t ∈ Y := by exact hK3
    have s4_3 : f s = f t := by
      calc f s = h s := by simp (disch := omega) only [hD1]
        _ = h t := hA1
        _ = f t := by simp (disch := omega) only [hD1]
    -- 4.4. instantiate s := s, t := t in line 3, from 4.1, 4.2, 4.3
    exact (s3 s s4_1 t s4_2 s4_3)
  -- 5. def:one-to-one, from 2, 4
  have s5 : Set.MapsTo h Y (f '' (A ∩ Y)) ∧ Set.InjOn h Y := ((Parley.Items.Stdlib.Functions.def_one_to_one (X := Y) (Y := f '' (A ∩ Y)) (f := h) s2)).mpr ⟨s2, s4⟩
  -- 6. proof
  have s6 : ∀ y ∈ f '' (A ∩ Y), ∃ x ∈ Y, y = h x := by
    intro y hK4
    -- 6.1. obtain x: def:image u := y, from H4, K4
    obtain ⟨x, s6_1a, s6_1b⟩ := ((Parley.Items.Stdlib.Functions.def_image (X := A) (Y := Y) (f := f) (u := y) (W := Set.univ) hH4 (Set.mapsTo_univ _ _))).mp hK4
    -- 6.2. restate D1, 6.1
    have s6_2 : y = h x := by exact s6_1b
    -- 6.3. exhibit, from 6.1, 6.2
    exact ⟨x, s6_1a, s6_2⟩
  -- 7. def:onto, from 2, 6
  have s7 : Set.MapsTo h Y (f '' (A ∩ Y)) ∧ Set.SurjOn h Y (f '' (A ∩ Y)) := ((Parley.Items.Stdlib.Functions.def_onto (X := Y) (Y := f '' (A ∩ Y)) (f := h) s2)).mpr ⟨s2, s6⟩
  -- 8. def:one-to-one-onto, from 5, 7
  have s8 : Set.MapsTo h Y (f '' (A ∩ Y)) ∧ Set.InjOn h Y ∧ Set.SurjOn h Y (f '' (A ∩ Y)) := ((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := Y) (Y := f '' (A ∩ Y)) (f := h) s5.1)).mpr ⟨s5, s7⟩
  -- 9. def:bijection, from 8
  have s9 : ∃ g : α → α, Set.BijOn g Y (f '' (A ∩ Y)) := by exact (Parley.Items.Stdlib.Functions.def_bijection (X := Y) (Y := f '' (A ∩ Y)) (f := h) s8)
  -- 10. mun:finite-part, from H2, H4
  have s10 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := A) (Y := Y) hH2 hH4)
  -- 11. mun:card-equal, from 9, 10
  (have hyp := (Parley.Items.Stdlib.Counting.mun_card_equal (X := Y) (Y := f '' (A ∩ Y)) s10 s9); simp only [← Set.Finite.cast_ncard_eq (((((s10).subset (fun _ hyp => hyp.2))).image _ : (f '' (A ∩ Y) : Set α).Finite)), ← Set.Finite.cast_ncard_eq ((s10 : (Y : Set α).Finite))] at hyp ⊢; exact_mod_cast hyp.symm)

end Parley.Proofs.Wiedijk.Derangements.OneToOneImageSize
