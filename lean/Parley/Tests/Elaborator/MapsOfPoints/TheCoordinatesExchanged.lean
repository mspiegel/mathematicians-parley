module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SProd
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/maps-of-points.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.MapsOfPoints.TheCoordinatesExchanged

theorem the_coordinates_exchanged (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (Y : Set ℤ) (hH2 : Y ⊆ (Set.univ : Set ℤ)) (hH3 : (X ×ˢ Y).Finite) :
    (((X ×ˢ Y).ncard : ℕ) : ℕ∞) = (Y ×ˢ X).encard := by
  set s : ℤ × ℤ → ℤ × ℤ := fun z : ℤ × ℤ => (z.2, z.1) with hD1
  -- 1. proof
  have s1 : ∀ z ∈ X ×ˢ Y, s z ∈ Y ×ˢ X := by
    intro z hK1
    -- 1.1. obtain x, y: thm:product-set-members, from K1
    obtain ⟨x, s1_1a, y, s1_1b, s1_1c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := X) (Y := Y) (z := z))).mp hK1
    -- 1.2. mun:pair-in-product, from 1.1
    have s1_2 : (y, x) ∈ Y ×ˢ X := ((Parley.Items.Stdlib.Sets.mun_pair_in_product (X := Y) (Y := X) (a := y) (b := x))).mpr ⟨s1_1b, s1_1a⟩
    -- 1.3. substitute s(x, y) = (y, x) (D1) into line 1.2
    have r32_1 : x ∈ X := by exact s1_1a
    have r32_2 : y ∈ Y := by exact s1_1b
    have s1_3 : s (x, y) ∈ Y ×ˢ X := Eq.subst (motive := (fun t : ℤ × ℤ => t ∈ Y ×ˢ X)) (show s (x, y) = (y, x) by simp only [hD1]).symm s1_2
    -- 1.4. substitute z = (x, y) (line 1.1) into line 1.3
    exact Eq.subst (motive := (fun t : ℤ × ℤ => s t ∈ Y ×ˢ X)) s1_1c.symm s1_3
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo s (X ×ˢ Y) (Y ×ˢ X) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := s) (X := X ×ˢ Y) (Y := Y ×ˢ X) s1)
  -- 3. proof
  have s3 : ∀ z ∈ X ×ˢ Y, ∀ w ∈ X ×ˢ Y, s z = s w → z = w := by
    intro z hK1
    intro w hK2
    intro hA1
    -- 3.1. obtain x, y: thm:product-set-members, from K1
    obtain ⟨x, s3_1a, y, s3_1b, s3_1c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := X) (Y := Y) (z := z))).mp hK1
    -- 3.2. obtain a, b: thm:product-set-members, from K2
    obtain ⟨a, s3_2a, b, s3_2b, s3_2c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := X) (Y := Y) (z := w))).mp hK2
    -- 3.3. substitute z = (x, y) (line 3.1) into A1
    have s3_3 : s (x, y) = s w := Eq.subst (motive := (fun t : ℤ × ℤ => s t = s w)) s3_1c hA1
    -- 3.4. substitute w = (a, b) (line 3.2) into line 3.3
    have s3_4 : s (x, y) = s (a, b) := Eq.subst (motive := (fun t : ℤ × ℤ => s (x, y) = s t)) s3_2c s3_3
    -- 3.5. calculation
    have r62_1 : x ∈ X := by exact s3_1a
    have r62_2 : y ∈ Y := by exact s3_1b
    have r62_3 : a ∈ X := by exact s3_2a
    have r62_4 : b ∈ Y := by exact s3_2b
    have s3_5 : ((y, x) : ℤ × ℤ) = (b, a) := by
      calc (y, x) = s (x, y) := by simp (disch := omega) only [hD1]
        _ = s (a, b) := s3_4
        _ = (b, a) := by simp (disch := omega) only [hD1]
    -- 3.6. mun:pair-parts-equal, from 3.5
    have s3_6 : y = b ∧ x = a := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_pair_parts_equal (a := y) (b := x) (c := b) (d := a))).mp s3_5).1, by exact (((Parley.Items.Stdlib.Sets.mun_pair_parts_equal (a := y) (b := x) (c := b) (d := a))).mp s3_5).2⟩
    -- 3.7. mun:pair-parts-equal, from 3.6
    have s3_7 : ((x, y) : ℤ × ℤ) = (a, b) := ((Parley.Items.Stdlib.Sets.mun_pair_parts_equal (a := x) (b := y) (c := a) (d := b))).mpr ⟨s3_6.2, s3_6.1⟩
    -- 3.8. calculation
    calc z = (x, y) := s3_1c
      _ = (a, b) := s3_7
      _ = w := s3_2c.symm
  -- 4. def:one-to-one, from 2, 3
  have s4 : Set.MapsTo s (X ×ˢ Y) (Y ×ˢ X) ∧ Set.InjOn s (X ×ˢ Y) := ((Parley.Items.Stdlib.Functions.def_one_to_one (X := X ×ˢ Y) (Y := Y ×ˢ X) (f := s) s2)).mpr ⟨s2, s3⟩
  -- 5. proof
  have s5 : ∀ w ∈ Y ×ˢ X, ∃ z ∈ X ×ˢ Y, w = s z := by
    intro w hK1
    -- 5.1. obtain b, a: thm:product-set-members, from K1
    obtain ⟨b, s5_1a, a, s5_1b, s5_1c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := Y) (Y := X) (z := w))).mp hK1
    -- 5.2. mun:pair-in-product, from 5.1
    have s5_2 : (a, b) ∈ X ×ˢ Y := ((Parley.Items.Stdlib.Sets.mun_pair_in_product (X := X) (Y := Y) (a := a) (b := b))).mpr ⟨s5_1b, s5_1a⟩
    -- 5.3. calculation
    have r97_1 : a ∈ X := by exact s5_1b
    have r97_2 : b ∈ Y := by exact s5_1a
    have s5_3 : w = s (a, b) := by
      calc w = (b, a) := s5_1c
        _ = s (a, b) := by simp (disch := omega) only [hD1]
    -- 5.4. exhibit, from 5.2, 5.3
    exact ⟨(a, b), s5_2, s5_3⟩
  -- 6. def:onto, from 2, 5
  have s6 : Set.MapsTo s (X ×ˢ Y) (Y ×ˢ X) ∧ Set.SurjOn s (X ×ˢ Y) (Y ×ˢ X) := ((Parley.Items.Stdlib.Functions.def_onto (X := X ×ˢ Y) (Y := Y ×ˢ X) (f := s) s2)).mpr ⟨s2, s5⟩
  -- 7. def:one-to-one-onto, from 4, 6
  have s7 : Set.MapsTo s (X ×ˢ Y) (Y ×ˢ X) ∧ Set.InjOn s (X ×ˢ Y) ∧ Set.SurjOn s (X ×ˢ Y) (Y ×ˢ X) := ((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := X ×ˢ Y) (Y := Y ×ˢ X) (f := s) s4.1)).mpr ⟨s4, s6⟩
  -- 8. def:bijection, from 7
  have s8 : ∃ g : ℤ × ℤ → ℤ × ℤ, Set.BijOn g (X ×ˢ Y) (Y ×ˢ X) := by exact (Parley.Items.Stdlib.Functions.def_bijection (X := X ×ˢ Y) (Y := Y ×ˢ X) (f := s) s7)
  -- 9. mun:card-equal, from H3, 8
  exact (Parley.Items.Stdlib.Counting.mun_card_equal (X := X ×ˢ Y) (Y := Y ×ˢ X) hH3 s8)

end Parley.Tests.Elaborator.MapsOfPoints.TheCoordinatesExchanged
