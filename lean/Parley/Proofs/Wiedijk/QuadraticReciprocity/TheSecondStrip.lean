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
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedParts
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.OffTheDiagonal
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.TheSecondStrip

theorem the_second_strip (p : ℤ) (hH1 : 0 < p) (q : ℤ) (hH2 : 0 < q) (h : ℤ) (hH3 : 0 < h) (k : ℤ) (hH4 : 0 < k) (hH5 : p = 2 * h + 1) (hH6 : (Int.gcd q p : ℤ) = 1) (v : ℤ × ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) h → (∀ y : ℤ, y ∈ Finset.Icc (1 : ℤ) k → v (x, y) = q * x - p * y)) (w : ℤ × ℤ → ℤ) (hD5 : ∀ y : ℤ, y ∈ Finset.Icc (1 : ℤ) k → (∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) h → w (y, x) = p * y - q * x)) :
    ({a ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) \ {z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v z < 0} | 2 * v a < q}.ncard : ℤ) = ({a ∈ {a ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) | w a < 0} | -q < 2 * w a}.ncard : ℤ) := by
  set! L : Set (ℤ × ℤ) := {z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v z < 0} with hD2
  have hD2_finite : L.Finite := by rw [hD2]; exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (fun _ hyp => hyp.1)
  set! U : Set (ℤ × ℤ) := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) \ L with hD3
  have hD3_finite : U.Finite := by rw [hD3]; exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (fun _ hyp => hyp.1)
  set! B : Set (ℤ × ℤ) := {z ∈ U | 2 * v z < q} with hD4
  have hD4_finite : B.Finite := by rw [hD4]; exact (hD3_finite).subset (fun _ hyp => hyp.1)
  set! M : Set (ℤ × ℤ) := {z ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) | w z < 0} with hD6
  have hD6_finite : M.Finite := by rw [hD6]; exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (fun _ hyp => hyp.1)
  set! C : Set (ℤ × ℤ) := {z ∈ M | -q < 2 * w z} with hD7
  have hD7_finite : C.Finite := by rw [hD7]; exact (hD6_finite).subset (fun _ hyp => hyp.1)
  change (B.ncard : ℤ) = (C.ncard : ℤ)
  set! s : ℤ × ℤ → ℤ × ℤ := fun z : ℤ × ℤ => (z.2, z.1) with hD8
  -- 1. proof
  have s1 : ∀ z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ), s z ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := by
    intro z hK1
    -- 1.1. obtain x, y: thm:product-set-members, from K1
    obtain ⟨x, s1_1a_obtained, y, s1_1b_obtained, s1_1c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (z := z))).mp hK1
    have s1_1a : x ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s1_1a_obtained
    have s1_1b : y ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s1_1b_obtained
    -- 1.2. mun:pair-in-product, from 1.1
    have s1_2 : (y, x) ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := ((Parley.Items.Stdlib.Sets.mun_pair_in_product (X := (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (a := y) (b := x))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s1_1b, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s1_1a⟩
    -- 1.3. substitute s(x, y) = (y, x) (D8) into line 1.2
    have r2451_1 : x ∈ Finset.Icc (1 : ℤ) h := by exact s1_1a
    have r2451_2 : y ∈ Finset.Icc (1 : ℤ) k := by exact s1_1b
    have s1_3 : s (x, y) ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := Eq.subst (motive := (fun t : ℤ × ℤ => t ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ))) (show s (x, y) = (y, x) by simp only [hD8]).symm s1_2
    -- 1.4. substitute z = (x, y) (line 1.1) into line 1.3
    exact Eq.subst (motive := (fun t : ℤ × ℤ => s t ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ))) s1_1c.symm s1_3
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo s ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) ((Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := s) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ)) s1)
  -- 3. mun:difference-subset, from D3
  have s3 : U ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := L))
  -- 4. mun:set-builder-subset, from D4
  have s4 : B ⊆ U := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => 2 * v z < q)) (X := U))
  -- 5. mun:subset-transitive, from 3, 4
  have s5 : B ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := B) (Y := U) (Z := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) s4 s3)
  -- 6. mun:set-builder-subset, from D6
  have s6 : M ⊆ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => w z < 0)) (X := (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ)))
  -- 7. mun:set-builder-subset, from D7
  have s7 : C ⊆ M := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => -q < 2 * w z)) (X := M))
  -- 8. mun:subset-transitive, from 6, 7
  have s8 : C ⊆ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := C) (Y := M) (Z := (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ)) s7 s6)
  -- 9. lem:size-of-the-rectangle
  have s9 : ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).Finite := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle.size_of_the_rectangle (h := h) hH3 (k := k) hH4).1
  -- 10. mun:finite-part, from 5, 9
  have s10 : B.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := B) s9 s5)
  -- 11. proof
  have s11 : ∀ z ∈ B, s z ∈ C := by
    intro z hK2
    -- 11.1. mun:in-subset, from K2, 5
    have s11_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := B) (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := z) s5 hK2)
    -- 11.2. obtain x, y: thm:product-set-members, from 11.1
    obtain ⟨x, s11_2a_obtained, y, s11_2b_obtained, s11_2c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (z := z))).mp s11_1
    have s11_2a : x ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s11_2a_obtained
    have s11_2b : y ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s11_2b_obtained
    -- 11.3. D1, from 11.2
    have s11_3 : v (x, y) = q * x - p * y := by simp (disch := omega) only [hD1 _ s11_2a _ s11_2b]
    -- 11.4. calculation
    have r2500_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s11_1
    have s11_4 : v z = q * x - p * y := by
      calc v z = v (x, y) := congrArg (fun t : ℤ × ℤ => v t) s11_2c
        _ = q * x - p * y := s11_3
    -- 11.5. mun:in-subset, from K2, 4
    have s11_5 : z ∈ U := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := B) (Y := U) (u := z) s4 hK2)
    -- 11.6. def:difference, from D3, 11.5
    have s11_6 : ¬ z ∈ L := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Z := L) (u := z))).mp s11_5).2
    -- 11.7. contradiction
    have s11_7 : ¬ q * x - p * y < 0 := by
      intro hS1
      -- 11.7.1. substitute v(z) = q·x − p·y (line 11.4) into S1
      have r2516_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s11_1
      have s11_7_1 : v z < 0 := Eq.subst (motive := (fun t : ℤ => t < 0)) s11_4.symm hS1
      -- 11.7.2. def:set-builder, from D2, 11.1, 11.7.1
      have s11_7_2 : z ∈ L := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => v z < 0)) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := z))).mpr ⟨s11_1, s11_7_1⟩
      exact s11_6 s11_7_2
    -- 11.8. lem:off-the-diagonal, from H5, H6, 11.2
    have s11_8 : q * x - p * y ≠ 0 := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OffTheDiagonal.off_the_diagonal (p := p) hH1 (q := q) hH2 (h := h) hH3 hH5 hH6 (x := x) s11_2a (y := y))
    -- 11.9. inequalities, from 11.7, 11.8
    have s11_9 : 0 < q * x - p * y := Or.elim (Ne.lt_or_gt s11_8) (fun h1 => by linarith only [s11_7, h1]) (fun h1 => by linarith only [s11_7, h1])
    -- 11.10. inequalities
    have s11_10 : p * y - q * x < 0 := by linarith only [s11_9]
    -- 11.11. def:set-builder, from D4, K2
    have r2534_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s11_1
    have s11_11 : 2 * v z < q := by
      have hI : 2 * v z < q := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => 2 * v z < q)) (X := U) (u := z))).mp hK2).2)
      exact hI
    -- 11.12. substitute v(z) = q·x − p·y (line 11.4) into line 11.11
    have s11_12 : 2 * (q * x - p * y) < q := Eq.subst (motive := (fun t : ℤ => 2 * t < q)) s11_4 s11_11
    -- 11.13. inequalities
    have s11_13 : -q < 2 * (p * y - q * x) := by linarith only [s11_12]
    -- 11.14. mun:pair-in-product, from 11.2
    have s11_14 : (y, x) ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := ((Parley.Items.Stdlib.Sets.mun_pair_in_product (X := (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (a := y) (b := x))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s11_2b, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s11_2a⟩
    -- 11.15. D5, from 11.2
    have s11_15 : w (y, x) = p * y - q * x := by simp (disch := omega) only [hD5 _ s11_2b _ s11_2a]
    -- 11.16. substitute w(y, x) = p·y − q·x (line 11.15) into line 11.10
    have s11_16 : w (y, x) < 0 := Eq.subst (motive := (fun t : ℤ => t < 0)) s11_15.symm s11_10
    -- 11.17. substitute w(y, x) = p·y − q·x (line 11.15) into line 11.13
    have s11_17 : -q < 2 * w (y, x) := Eq.subst (motive := (fun t : ℤ => -q < 2 * t)) s11_15.symm s11_13
    -- 11.18. def:set-builder, from D6, 11.14, 11.16
    have s11_18 : (y, x) ∈ M := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => w z < 0)) (X := (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ)) (u := (y, x)))).mpr ⟨s11_14, s11_16⟩
    -- 11.19. def:set-builder, from D7, 11.17, 11.18
    have s11_19 : (y, x) ∈ C := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => -q < 2 * w z)) (X := M) (u := (y, x)))).mpr ⟨s11_18, s11_17⟩
    -- 11.20. calculation
    have r2564_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s11_1
    have s11_20 : s z = (y, x) := by
      calc s z = s (x, y) := congrArg (fun t : ℤ × ℤ => s t) s11_2c
        _ = (y, x) := by simp (disch := omega) only [hD8]
    -- 11.21. substitute s(z) = (y, x) (line 11.20) into line 11.19
    have r2570_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s11_1
    exact Eq.subst (motive := (fun t : ℤ × ℤ => t ∈ C)) s11_20.symm s11_19
  -- 12. proof
  have s12 : ∀ z ∈ B, ∀ t ∈ B, s z = s t → z = t := by
    intro z hK3
    intro t hK4
    intro hA1
    -- 12.1. mun:in-subset, from K3, 5
    have s12_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := B) (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := z) s5 hK3)
    -- 12.2. mun:in-subset, from K4, 5
    have s12_2 : t ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := B) (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := t) s5 hK4)
    -- 12.3. obtain x, y: thm:product-set-members, from 12.1
    obtain ⟨x, s12_3a_obtained, y, s12_3b_obtained, s12_3c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (z := z))).mp s12_1
    have s12_3a : x ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s12_3a_obtained
    have s12_3b : y ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s12_3b_obtained
    -- 12.4. obtain a, b: thm:product-set-members, from 12.2
    obtain ⟨a, s12_4a_obtained, b, s12_4b_obtained, s12_4c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (z := t))).mp s12_2
    have s12_4a : a ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s12_4a_obtained
    have s12_4b : b ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s12_4b_obtained
    -- 12.5. calculation
    have r2592_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s12_1
    have r2592_2 : t ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact s12_2
    have s12_5 : ((y, x) : ℤ × ℤ) = (b, a) := by
      calc (y, x) = s (x, y) := by simp (disch := omega) only [hD8]
        _ = s z := congrArg (fun u : ℤ × ℤ => s u) s12_3c.symm
        _ = s t := hA1
        _ = s (a, b) := congrArg (fun u : ℤ × ℤ => s u) s12_4c
        _ = (b, a) := by simp (disch := omega) only [hD8]
    -- 12.6. mun:pair-parts-equal, from 12.5
    have s12_6 : y = b ∧ x = a := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_pair_parts_equal (a := y) (b := x) (c := b) (d := a))).mp s12_5).1, by exact (((Parley.Items.Stdlib.Sets.mun_pair_parts_equal (a := y) (b := x) (c := b) (d := a))).mp s12_5).2⟩
    -- 12.7. mun:pair-parts-equal, from 12.6
    have s12_7 : ((x, y) : ℤ × ℤ) = (a, b) := ((Parley.Items.Stdlib.Sets.mun_pair_parts_equal (a := x) (b := y) (c := a) (d := b))).mpr ⟨s12_6.2, s12_6.1⟩
    -- 12.8. calculation
    calc z = (x, y) := s12_3c
      _ = (a, b) := s12_7
      _ = t := s12_4c.symm
  -- 13. proof
  have s13 : ∀ u ∈ C, ∃ z ∈ B, u = s z := by
    intro u hK5
    -- 13.1. mun:in-subset, from K5, 8
    have s13_1 : u ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := C) (Y := (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ)) (u := u) s8 hK5)
    -- 13.2. obtain y, x: thm:product-set-members, from 13.1
    obtain ⟨y, s13_2a_obtained, x, s13_2b_obtained, s13_2c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (z := u))).mp s13_1
    have s13_2a : y ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s13_2a_obtained
    have s13_2b : x ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s13_2b_obtained
    -- 13.3. D5, from 13.2
    have s13_3 : w (y, x) = p * y - q * x := by simp (disch := omega) only [hD5 _ s13_2a _ s13_2b]
    -- 13.4. calculation
    have r2627_1 : u ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact s13_1
    have s13_4 : w u = p * y - q * x := by
      calc w u = w (y, x) := congrArg (fun t : ℤ × ℤ => w t) s13_2c
        _ = p * y - q * x := s13_3
    -- 13.5. mun:in-subset, from K5, 7
    have s13_5 : u ∈ M := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := C) (Y := M) (u := u) s7 hK5)
    -- 13.6. def:set-builder, from D6, 13.5
    have r2636_1 : u ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact s13_1
    have s13_6 : w u < 0 := by
      have hI : w u < 0 := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => w z < 0)) (X := (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ)) (u := u))).mp s13_5).2)
      exact hI
    -- 13.7. def:set-builder, from D7, K5
    have r2640_1 : u ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact s13_1
    have s13_7 : -q < 2 * w u := by
      have hI : -q < 2 * w u := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => -q < 2 * w z)) (X := M) (u := u))).mp hK5).2)
      exact hI
    -- 13.8. substitute w(u) = p·y − q·x (line 13.4) into line 13.6
    have s13_8 : p * y - q * x < 0 := Eq.subst (motive := (fun t : ℤ => t < 0)) s13_4 s13_6
    -- 13.9. substitute w(u) = p·y − q·x (line 13.4) into line 13.7
    have s13_9 : -q < 2 * (p * y - q * x) := Eq.subst (motive := (fun t : ℤ => -q < 2 * t)) s13_4 s13_7
    -- 13.10. inequalities
    have s13_10 : 0 ≤ q * x - p * y := by linarith only [s13_8]
    -- 13.11. inequalities
    have s13_11 : 2 * (q * x - p * y) < q := by linarith only [s13_9]
    -- 13.12. D1, from 13.2
    have s13_12 : v (x, y) = q * x - p * y := by simp (disch := omega) only [hD1 _ s13_2b _ s13_2a]
    -- 13.13. inequalities, from 13.10
    have s13_13 : ¬ q * x - p * y < 0 := by linarith only [s13_10]
    -- 13.14. substitute v(x, y) = q·x − p·y (line 13.12) into line 13.13
    have s13_14 : ¬ v (x, y) < 0 := Eq.subst (motive := (fun t : ℤ => ¬ t < 0)) s13_12.symm s13_13
    -- 13.15. substitute v(x, y) = q·x − p·y (line 13.12) into line 13.11
    have s13_15 : 2 * v (x, y) < q := Eq.subst (motive := (fun t : ℤ => 2 * t < q)) s13_12.symm s13_11
    -- 13.16. mun:pair-in-product, from 13.2
    have s13_16 : (x, y) ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := ((Parley.Items.Stdlib.Sets.mun_pair_in_product (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (a := x) (b := y))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s13_2b, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s13_2a⟩
    -- 13.17. contradiction
    have s13_17 : ¬ (x, y) ∈ L := by
      intro hS2
      -- 13.17.1. def:set-builder, from D2, S2
      have s13_17_1 : v (x, y) < 0 := by
        have hI : v (x, y) < 0 := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => v z < 0)) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (u := (x, y)))).mp hS2).2)
        exact hI
      exact s13_14 s13_17_1
    -- 13.18. def:difference, from D3, 13.16, 13.17
    have s13_18 : (x, y) ∈ U := ((Parley.Items.Stdlib.Sets.def_difference (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Z := L) (u := (x, y)))).mpr ⟨s13_16, s13_17⟩
    -- 13.19. def:set-builder, from D4, 13.15, 13.18
    have s13_19 : (x, y) ∈ B := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun z : ℤ × ℤ => 2 * v z < q)) (X := U) (u := (x, y)))).mpr ⟨s13_18, s13_15⟩
    -- 13.20. calculation
    have s13_20 : u = s (x, y) := by
      calc u = (y, x) := s13_2c
        _ = s (x, y) := by simp (disch := omega) only [hD8]
    -- 13.21. exhibit, from 13.19, 13.20
    exact ⟨(x, y), s13_19, s13_20⟩
  -- 14. lem:matched-parts, from 2, 5, 8, 10, 11, 12, 13
  (have hyp := (Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedParts.matched_parts (A := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (B := (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ)) (f := s) s2 (Y := B) s5 (Z := C) s8 s10 s11 s12 s13); simp only [← Set.Finite.cast_ncard_eq ((hD4_finite : (B : Set (ℤ × ℤ)).Finite)), ← Set.Finite.cast_ncard_eq ((hD7_finite : (C : Set (ℤ × ℤ)).Finite))] at hyp ⊢; exact_mod_cast hyp)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.TheSecondStrip
