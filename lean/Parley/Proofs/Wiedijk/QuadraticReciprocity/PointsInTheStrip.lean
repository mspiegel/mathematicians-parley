module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SProd
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedParts
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.PointGivesRemainder
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.RemainderGivesPoint
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.PointsInTheStrip

theorem points_in_the_strip (p : ℤ) (hH1 : 0 < p) (q : ℤ) (hH2 : 0 < q) (h : ℤ) (hH3 : 0 < h) (k : ℤ) (hH4 : 0 < k) (hH5 : p = 2 * h + 1) (hH6 : q = 2 * k + 1) (v : ℤ × ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) h → (∀ y : ℤ, y ∈ Finset.Icc (1 : ℤ) k → v (x, y) = q * x - p * y)) :
    ({a ∈ {z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v z < 0} | -p < 2 * v a}.ncard : ℤ) = ({a ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (q * a % p) > p}.ncard : ℤ) := by
  set! L : Set (ℤ × ℤ) := {z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v z < 0} with hD2
  have hD2_finite : L.Finite := by rw [hD2]; exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (fun _ hyp => hyp.1)
  set! A : Set (ℤ × ℤ) := {z ∈ L | -p < 2 * v z} with hD3
  have hD3_finite : A.Finite := by rw [hD3]; exact (hD2_finite).subset (fun _ hyp => hyp.1)
  set! K : Set ℤ := {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (q * x % p) > p} with hD4
  have hD4_finite : K.Finite := by rw [hD4]; exact (Set.finite_Icc _ _).subset (fun _ hyp => hyp.1)
  change (A.ncard : ℤ) = (K.ncard : ℤ)
  set! c : ℤ × ℤ → ℤ := fun z : ℤ × ℤ => z.1 with hD5
  -- 1. proof
  have s1 : ∀ z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ), c z ∈ Finset.Icc (1 : ℤ) h := by
    intro z hK1
    -- 1.1. obtain x, y: thm:product-set-members, from K1
    obtain ⟨x, s1_1a_obtained, y, s1_1b_obtained, s1_1c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (z := z))).mp hK1
    have s1_1a : x ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s1_1a_obtained
    have s1_1b : y ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s1_1b_obtained
    -- 1.2. D5, from 1.1
    have s1_2 : c (x, y) = x := by simp (disch := omega) only [hD5]
    -- 1.3. substitute c(x, y) = x (line 1.2) into line 1.1
    have s1_3 : c (x, y) ∈ Finset.Icc (1 : ℤ) h := Eq.subst (motive := (fun t : ℤ => t ∈ Finset.Icc (1 : ℤ) h)) s1_2.symm s1_1a
    -- 1.4. substitute z = (x, y) (line 1.1) into line 1.3
    exact Eq.subst (motive := (fun t : ℤ × ℤ => c t ∈ Finset.Icc (1 : ℤ) h)) s1_1c.symm s1_3
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo c ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := c) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s1))
  -- 3. lem:size-of-the-rectangle
  have s3a : ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).Finite := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle.size_of_the_rectangle (h := h) hH3 (k := k) hH4).1
  have s3b : (((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).ncard : ℤ) = h * k := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle.size_of_the_rectangle (h := h) hH3 (k := k) hH4).2
  -- 4. mun:set-builder-subset, from D2
  have s4 : L ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => v z < 0)) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)))
  -- 5. mun:set-builder-subset, from D3
  have s5 : A ⊆ L := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => -p < 2 * v z)) (X := L))
  -- 6. mun:subset-transitive, from 4, 5
  have s6 : A ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := A) (Y := L) (Z := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) s5 s4)
  -- 7. mun:set-builder-subset, from D4
  have s7 : K ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun x : ℤ => p < 2 * (q * x % p))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)))
  -- 8. mun:finite-part, from 3, 6
  have s8 : A.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := A) s3a s6)
  -- 9. proof
  have s9 : ∀ z ∈ A, ∃ x : ℤ, x ∈ Finset.Icc 1 h ∧ (∃ y : ℤ, y ∈ Finset.Icc 1 k ∧ ((z = (x, y) ∧ -p < 2 * (q * x - p * y)) ∧ q * x - p * y < 0)) := by
    intro z hK2
    -- 9.1. mun:in-subset, from K2, 6
    have s9_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A) (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := z) s6 hK2)
    -- 9.2. mun:in-subset, from K2, 5
    have s9_2 : z ∈ L := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A) (Y := L) (u := z) s5 hK2)
    -- 9.3. obtain x, y: thm:product-set-members, from 9.1
    obtain ⟨x, s9_3a_obtained, y, s9_3b_obtained, s9_3c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (z := z))).mp s9_1
    have s9_3a : x ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s9_3a_obtained
    have s9_3b : y ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s9_3b_obtained
    -- 9.4. D1, from 9.3
    have s9_4 : v (x, y) = q * x - p * y := by simp (disch := omega) only [hD1 _ s9_3a _ s9_3b]
    -- 9.5. calculation
    have r1794_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s9_1
    have s9_5 : v z = q * x - p * y := by
      calc v z = v (x, y) := congrArg (fun t : ℤ × ℤ => v t) s9_3c
        _ = q * x - p * y := s9_4
    -- 9.6. def:set-builder, from D3, K2
    have r1800_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s9_1
    have s9_6 : -p < 2 * v z := by
      have hI : -p < 2 * v z := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => -p < 2 * v z)) (X := L) (u := z))).mp hK2).2)
      exact hI
    -- 9.7. def:set-builder, from D2, 9.2
    have r1804_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s9_1
    have s9_7 : v z < 0 := by
      have hI : v z < 0 := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => v z < 0)) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := z))).mp s9_2).2)
      exact hI
    -- 9.8. substitute v(z) = q·x − p·y (line 9.5) into line 9.6
    have s9_8 : -p < 2 * (q * x - p * y) := Eq.subst (motive := (fun t : ℤ => -p < 2 * t)) s9_5 s9_6
    -- 9.9. substitute v(z) = q·x − p·y (line 9.5) into line 9.7
    have s9_9 : q * x - p * y < 0 := Eq.subst (motive := (fun t : ℤ => t < 0)) s9_5 s9_7
    -- 9.10. exhibit, from 9.3, 9.8, 9.9
    exact ⟨x, s9_3a, y, s9_3b, ⟨⟨s9_3c, s9_8⟩, s9_9⟩⟩
  -- 10. proof
  have s10 : ∀ z ∈ A, c z ∈ K := by
    intro z hK3
    -- 10.1. instantiate z := z in line 9, from K3
    have s10_1 : ∃ x : ℤ, x ∈ Finset.Icc 1 h ∧ (∃ y : ℤ, y ∈ Finset.Icc 1 k ∧ ((z = (x, y) ∧ -p < 2 * (q * x - p * y)) ∧ q * x - p * y < 0)) := by exact (s9 z hK3)
    -- 10.2. obtain x, y from line 10.1
    obtain ⟨x, s10_2a, y, s10_2b, ⟨⟨s10_2c, s10_2d⟩, s10_2e⟩⟩ := s10_1
    -- 10.3. lem:point-gives-remainder c := q·x, from 10.2
    have s10_3 : 2 * (q * x % p) > p := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.PointGivesRemainder.point_gives_remainder (p := p) hH1 (c := q * x) (y := y) s10_2d s10_2e).2
    -- 10.4. def:set-builder, from D4, 10.2, 10.3
    have s10_4 : x ∈ K := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => p < 2 * (q * x % p))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s10_2a, s10_3⟩
    -- 10.5. calculation
    have r1833_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A) (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := z) s6 hK3)
    have s10_5 : c z = x := by
      calc c z = c (x, y) := congrArg (fun t : ℤ × ℤ => c t) s10_2c
        _ = x := by simp (disch := omega) only [hD5]
    -- 10.6. substitute c(z) = x (line 10.5) into line 10.4
    have r1839_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A) (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := z) s6 hK3)
    exact Eq.subst (motive := (fun t : ℤ => t ∈ K)) s10_5.symm s10_4
  -- 11. proof
  have s11 : ∀ s ∈ A, ∀ t ∈ A, c s = c t → s = t := by
    intro s hK4
    intro t hK5
    intro hA1
    -- 11.1. instantiate z := s in line 9, from K4
    have s11_1 : ∃ x : ℤ, x ∈ Finset.Icc 1 h ∧ (∃ y : ℤ, y ∈ Finset.Icc 1 k ∧ ((s = (x, y) ∧ -p < 2 * (q * x - p * y)) ∧ q * x - p * y < 0)) := by exact (s9 s hK4)
    -- 11.2. obtain x, y from line 11.1
    obtain ⟨x, s11_2a, y, s11_2b, ⟨⟨s11_2c, s11_2d⟩, s11_2e⟩⟩ := s11_1
    -- 11.3. instantiate z := t in line 9, from K5
    have s11_3 : ∃ x : ℤ, x ∈ Finset.Icc 1 h ∧ (∃ y : ℤ, y ∈ Finset.Icc 1 k ∧ ((t = (x, y) ∧ -p < 2 * (q * x - p * y)) ∧ q * x - p * y < 0)) := by exact (s9 t hK5)
    -- 11.4. obtain a, b from line 11.3
    obtain ⟨a, s11_4a, b, s11_4b, ⟨⟨s11_4c, s11_4d⟩, s11_4e⟩⟩ := s11_3
    -- 11.5. calculation
    have r1861_1 : s ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A) (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := s) s6 hK4)
    have r1861_2 : t ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A) (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := t) s6 hK5)
    have s11_5 : x = a := by
      calc x = c (x, y) := by simp (disch := omega) only [hD5]
        _ = c s := congrArg (fun u : ℤ × ℤ => c u) s11_2c.symm
        _ = c t := hA1
        _ = c (a, b) := congrArg (fun u : ℤ × ℤ => c u) s11_4c
        _ = a := by simp (disch := omega) only [hD5]
    -- 11.6. lem:point-gives-remainder c := q·x, from 11.2
    have s11_6 : q * x % p = q * x - p * y + p := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.PointGivesRemainder.point_gives_remainder (p := p) hH1 (c := q * x) (y := y) s11_2d s11_2e).1
    -- 11.7. lem:point-gives-remainder c := q·a, y := b, from 11.4
    have s11_7 : q * a % p = q * a - p * b + p := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.PointGivesRemainder.point_gives_remainder (p := p) hH1 (c := q * a) (y := b) s11_4d s11_4e).1
    -- 11.8. calculation
    have s11_8 : y * p = b * p := by
      calc y * p = q * x + p - (q * x - p * y + p) := by ring1
        _ = q * x + p - q * x % p := congrArg (fun u : ℤ => q * x + p - u) s11_6.symm
        _ = q * a + p - q * a % p := congrArg (fun u : ℤ => q * u + p - q * u % p) s11_5
        _ = q * a + p - (q * a - p * b + p) := congrArg (fun u : ℤ => q * a + p - u) s11_7
        _ = b * p := by ring1
    -- 11.9. mun:multiply-cancel, from 11.8
    have r1885_1 : p ≠ 0 := hH1.ne'
    have s11_9 : y = b := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_cancel (a := y) (b := b) (c := p) s11_8 r1885_1)
    -- 11.10. mun:pair-parts-equal, from 11.5, 11.9
    have s11_10 : ((x, y) : ℤ × ℤ) = (a, b) := ((Parley.Items.Stdlib.Sets.mun_pair_parts_equal (a := x) (b := y) (c := a) (d := b))).mpr ⟨s11_5, s11_9⟩
    -- 11.11. calculation
    calc s = (x, y) := s11_2c
      _ = (a, b) := s11_10
      _ = t := s11_4c.symm
  -- 12. proof
  have s12 : ∀ x ∈ K, ∃ z ∈ A, x = c z := by
    intro x hK6
    -- 12.1. mun:in-subset, from K6, 7
    have s12_1 : x ∈ Finset.Icc (1 : ℤ) h := by
      have hI : x ∈ Finset.Icc (1 : ℤ) h := by (have hyp := ((Parley.Items.Stdlib.Sets.mun_in_subset (X := K) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x) s7 hK6)); simp only [Finset.mem_Icc]; exact hyp)
      exact hI
    -- 12.2. def:set-builder, from D4, K6
    have s12_2 : 2 * (q * x % p) > p := by
      have hI : p < 2 * (q * x % p) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => p < 2 * (q * x % p))) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (u := x))).mp hK6).2)
      exact hI
    -- 12.3. lem:remainder-gives-point, from H5, H6, 12.1, 12.2
    have s12_3 : ∃ y : ℤ, y ∈ Finset.Icc 1 k ∧ (-p < 2 * (q * x - p * y) ∧ q * x - p * y < 0) := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.RemainderGivesPoint.remainder_gives_point (p := p) hH1 (q := q) hH2 (h := h) hH3 (k := k) hH4 hH5 hH6 (x := x) s12_1 s12_2)
    -- 12.4. obtain y from line 12.3
    obtain ⟨y, s12_4a, ⟨s12_4b, s12_4c⟩⟩ := s12_3
    -- 12.5. D1, from 12.1, 12.4
    have s12_5 : v (x, y) = q * x - p * y := by simp (disch := omega) only [hD1 _ s12_1 _ s12_4a]
    -- 12.6. substitute v(x, y) = q·x − p·y (line 12.5) into line 12.4
    have r1917_1 : x ∈ Finset.Icc (1 : ℤ) h := by exact s12_1
    have s12_6 : v (x, y) < 0 := Eq.subst (motive := (fun t : ℤ => t < 0)) s12_5.symm s12_4c
    -- 12.7. substitute v(x, y) = q·x − p·y (line 12.5) into line 12.4
    have r1921_1 : x ∈ Finset.Icc (1 : ℤ) h := by exact s12_1
    have s12_7 : -p < 2 * v (x, y) := Eq.subst (motive := (fun t : ℤ => -p < 2 * t)) s12_5.symm s12_4b
    -- 12.8. mun:pair-in-product, from 12.1, 12.4
    have s12_8 : (x, y) ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := ((Parley.Items.Stdlib.Sets.mun_pair_in_product (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (a := x) (b := y))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s12_1, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s12_4a⟩
    -- 12.9. def:set-builder, from D2, 12.6, 12.8
    have s12_9 : (x, y) ∈ L := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => v z < 0)) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := (x, y)))).mpr ⟨s12_8, s12_6⟩
    -- 12.10. def:set-builder, from D3, 12.7, 12.9
    have s12_10 : (x, y) ∈ A := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => -p < 2 * v z)) (X := L) (u := (x, y)))).mpr ⟨s12_9, s12_7⟩
    -- 12.11. D5, from 12.1, 12.4
    have s12_11 : x = c (x, y) := by simp (disch := omega) only [hD5]
    -- 12.12. exhibit, from 12.10, 12.11
    exact ⟨(x, y), s12_10, s12_11⟩
  -- 13. lem:matched-parts, from 2, 6, 7, 8, 10, 11, 12
  (have hyp := (Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedParts.matched_parts (A := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (B := (Set.Icc (1 : ℤ) h : Set ℤ)) (f := c) s2 (Y := A) s6 (Z := K) s7 s8 s10 s11 s12); simp only [← Set.Finite.cast_ncard_eq ((hD3_finite : (A : Set (ℤ × ℤ)).Finite)), ← Set.Finite.cast_ncard_eq ((hD4_finite : (K : Set ℤ).Finite))] at hyp ⊢; exact_mod_cast hyp)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.PointsInTheStrip
