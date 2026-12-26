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
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedByATurn
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.TurnedIntoRange

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.TheHalfTurn

theorem the_half_turn (p : ℤ) (hH1 : 0 < p) (q : ℤ) (hH2 : 0 < q) (h : ℤ) (hH3 : 0 < h) (k : ℤ) (hH4 : 0 < k) (hH5 : p = 2 * h + 1) (hH6 : q = 2 * k + 1) (v : ℤ × ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) h → (∀ y : ℤ, y ∈ Finset.Icc (1 : ℤ) k → v (x, y) = q * x - p * y)) :
    (({a ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v a < 0} \ {a ∈ {a ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v a < 0} | -p < 2 * v a}).ncard : ℤ) = ((((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) \ {a ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v a < 0}) \ {a ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) \ {z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v z < 0} | 2 * v a < q}).ncard : ℤ) := by
  set L : Set (ℤ × ℤ) := {z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v z < 0} with hD2
  have hD2_finite : L.Finite := by rw [hD2]; exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (fun _ hyp => hyp.1)
  set A : Set (ℤ × ℤ) := {z ∈ L | -p < 2 * v z} with hD3
  have hD3_finite : A.Finite := by rw [hD3]; exact (hD2_finite).subset (fun _ hyp => hyp.1)
  set U : Set (ℤ × ℤ) := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) \ L with hD4
  have hD4_finite : U.Finite := by rw [hD4]; exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (fun _ hyp => hyp.1)
  set B : Set (ℤ × ℤ) := {z ∈ U | 2 * v z < q} with hD5
  have hD5_finite : B.Finite := by rw [hD5]; exact (hD4_finite).subset (fun _ hyp => hyp.1)
  set g : ℤ × ℤ → ℤ × ℤ := fun z : ℤ × ℤ => (h + 1 - z.1, k + 1 - z.2) with hD6
  -- 1. proof
  have s1 : ∀ z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ), g z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by
    intro z hK1
    -- 1.1. obtain x, y: thm:product-set-members, from K1
    obtain ⟨x, s1_1a_obtained, y, s1_1b_obtained, s1_1c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (z := z))).mp hK1
    have s1_1a : x ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s1_1a_obtained
    have s1_1b : y ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s1_1b_obtained
    -- 1.2. lem:turned-into-range, from 1.1
    have s1_2 : h + 1 - x ∈ Finset.Icc (1 : ℤ) h := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.TurnedIntoRange.turned_into_range (h := h) hH3 (x := x) s1_1a)
    -- 1.3. lem:turned-into-range, from 1.1
    have s1_3 : k + 1 - y ∈ Finset.Icc (1 : ℤ) k := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.TurnedIntoRange.turned_into_range (h := k) hH4 (x := y) s1_1b)
    -- 1.4. mun:pair-in-product, from 1.2, 1.3
    have s1_4 : (h + 1 - x, k + 1 - y) ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := ((Parley.Items.Stdlib.Sets.mun_pair_in_product (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (a := h + 1 - x) (b := k + 1 - y))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s1_2, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s1_3⟩
    -- 1.5. substitute g(x, y) = (h + 1 − x, k + 1 − y) (D6) into line 1.4
    have r2240_1 : x ∈ Finset.Icc (1 : ℤ) h := by exact s1_1a
    have r2240_2 : y ∈ Finset.Icc (1 : ℤ) k := by exact s1_1b
    have s1_5 : g (x, y) ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := Eq.subst (motive := (fun t : ℤ × ℤ => t ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ))) (show g (x, y) = (h + 1 - x, k + 1 - y) by simp only [hD6]).symm s1_4
    -- 1.6. substitute z = (x, y) (line 1.1) into line 1.5
    exact Eq.subst (motive := (fun t : ℤ × ℤ => g t ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ))) s1_1c.symm s1_5
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo g ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) s1)
  -- 3. proof
  have s3 : ∀ z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ), True := by
    intro z hK2
    -- 3.1. obtain x, y: thm:product-set-members, from K2
    obtain ⟨x, s3_1a_obtained, y, s3_1b_obtained, s3_1c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (z := z))).mp hK2
    have s3_1a : x ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s3_1a_obtained
    have s3_1b : y ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s3_1b_obtained
    -- 3.2. membership, from D1, 3.1
    -- 3.3. substitute z = (x, y) (line 3.1) into line 3.2
    exact trivial
  -- 4. mun:function-into, from 3
  have s4 : Set.MapsTo v ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := v) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := (Set.univ : Set ℤ)) (by intro x _; exact Set.mem_univ _))
  -- 5. proof
  have s5 : ∀ z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ), ∃ x : ℤ, x ∈ Finset.Icc 1 h ∧ (∃ y : ℤ, y ∈ Finset.Icc 1 k ∧ (z = (x, y) ∧ g z = (h + 1 - x, k + 1 - y))) := by
    intro z hK3
    -- 5.1. obtain x, y: thm:product-set-members, from K3
    obtain ⟨x, s5_1a_obtained, y, s5_1b_obtained, s5_1c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) (z := z))).mp hK3
    have s5_1a : x ∈ Finset.Icc (1 : ℤ) h := Finset.mem_Icc.mpr s5_1a_obtained
    have s5_1b : y ∈ Finset.Icc (1 : ℤ) k := Finset.mem_Icc.mpr s5_1b_obtained
    -- 5.2. calculation
    have r2276_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact hK3
    have s5_2 : g z = (h + 1 - x, k + 1 - y) := by
      calc g z = g (x, y) := congrArg (fun t : ℤ × ℤ => g t) s5_1c
        _ = (h + 1 - x, k + 1 - y) := by simp (disch := omega) only [hD6]
    -- 5.3. exhibit, from 5.1, 5.2
    exact ⟨x, s5_1a, y, s5_1b, ⟨s5_1c, s5_2⟩⟩
  -- 6. proof
  have s6 : ∀ z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ), 2 * v (g z) = q - p - 2 * v z := by
    intro z hK4
    -- 6.1. instantiate z := z in line 5, from K4
    have s6_1 : ∃ x : ℤ, x ∈ Finset.Icc 1 h ∧ (∃ y : ℤ, y ∈ Finset.Icc 1 k ∧ (z = (x, y) ∧ g z = (h + 1 - x, k + 1 - y))) := by exact (s5 z hK4)
    -- 6.2. obtain x, y from line 6.1
    obtain ⟨x, s6_2a, y, s6_2b, ⟨s6_2c, s6_2d⟩⟩ := s6_1
    -- 6.3. lem:turned-into-range, from 6.2
    have s6_3 : h + 1 - x ∈ Finset.Icc (1 : ℤ) h := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.TurnedIntoRange.turned_into_range (h := h) hH3 (x := x) s6_2a)
    -- 6.4. lem:turned-into-range, from 6.2
    have s6_4 : k + 1 - y ∈ Finset.Icc (1 : ℤ) k := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.TurnedIntoRange.turned_into_range (h := k) hH4 (x := y) s6_2b)
    -- 6.5. D1, from 6.3, 6.4
    have s6_5 : v (h + 1 - x, k + 1 - y) = q * (h + 1 - x) - p * (k + 1 - y) := by simp (disch := omega) only [hD1 _ s6_3 _ s6_4]
    -- 6.6. D1, from 6.2
    have s6_6 : v (x, y) = q * x - p * y := by simp (disch := omega) only [hD1 _ s6_2a _ s6_2b]
    -- 6.7. calculation
    have r2307_1 : g z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (s1 z hK4)
    have r2307_2 : h + 1 - x ∈ Finset.Icc (1 : ℤ) h := by exact s6_3
    have r2307_3 : k + 1 - y ∈ Finset.Icc (1 : ℤ) k := by exact s6_4
    have s6_7 : v (g z) = q * (h + 1 - x) - p * (k + 1 - y) := by
      calc v (g z) = v (h + 1 - x, k + 1 - y) := congrArg (fun t : ℤ × ℤ => v t) s6_2d
        _ = q * (h + 1 - x) - p * (k + 1 - y) := s6_5
    -- 6.8. calculation
    have s6_8 : v z = q * x - p * y := by
      calc v z = v (x, y) := congrArg (fun t : ℤ × ℤ => v t) s6_2c
        _ = q * x - p * y := s6_6
    -- 6.9. algebra
    have s6_9 : 2 * (q * (h + 1 - x) - p * (k + 1 - y)) = q * (2 * h + 1) - p * (2 * k + 1) + q - p - 2 * (q * x - p * y) := by ring1
    -- 6.10. calculation
    have r2323_1 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact hK4
    have r2323_3 : g z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (s1 z hK4)
    calc 2 * v (g z) = 2 * (q * (h + 1 - x) - p * (k + 1 - y)) := congrArg (fun t : ℤ => 2 * t) s6_7
      _ = q * (2 * h + 1) - p * (2 * k + 1) + q - p - 2 * (q * x - p * y) := s6_9
      _ = q * p - p * (2 * k + 1) + q - p - 2 * (q * x - p * y) := congrArg (fun t : ℤ => q * t - p * (2 * k + 1) + q - p - 2 * (q * x - p * y)) hH5.symm
      _ = q * p - p * q + q - p - 2 * (q * x - p * y) := congrArg (fun t : ℤ => q * p - p * t + q - p - 2 * (q * x - p * y)) hH6.symm
      _ = q * p - p * q + q - p - 2 * v z := congrArg (fun t : ℤ => q * p - p * q + q - p - 2 * t) s6_8.symm
      _ = q - p - 2 * v z := by ring1
  -- 7. proof
  have s7 : ∀ z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ), g (g z) = z := by
    intro z hK5
    -- 7.1. instantiate z := z in line 5, from K5
    have s7_1 : ∃ x : ℤ, x ∈ Finset.Icc 1 h ∧ (∃ y : ℤ, y ∈ Finset.Icc 1 k ∧ (z = (x, y) ∧ g z = (h + 1 - x, k + 1 - y))) := by exact (s5 z hK5)
    -- 7.2. obtain x, y from line 7.1
    obtain ⟨x, s7_2a, y, s7_2b, ⟨s7_2c, s7_2d⟩⟩ := s7_1
    -- 7.3. lem:turned-into-range, from 7.2
    have s7_3 : h + 1 - x ∈ Finset.Icc (1 : ℤ) h := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.TurnedIntoRange.turned_into_range (h := h) hH3 (x := x) s7_2a)
    -- 7.4. lem:turned-into-range, from 7.2
    have s7_4 : k + 1 - y ∈ Finset.Icc (1 : ℤ) k := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.TurnedIntoRange.turned_into_range (h := k) hH4 (x := y) s7_2b)
    -- 7.5. calculation
    have r2351_1 : g z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (s1 z hK5)
    have r2351_2 : z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact hK5
    have r2351_3 : h + 1 - x ∈ Finset.Icc (1 : ℤ) h := by exact s7_3
    have r2351_4 : k + 1 - y ∈ Finset.Icc (1 : ℤ) k := by exact s7_4
    calc g (g z) = g (h + 1 - x, k + 1 - y) := congrArg (fun t : ℤ × ℤ => g t) s7_2d
      _ = (h + 1 - (h + 1 - x), k + 1 - (k + 1 - y)) := by simp (disch := omega) only [hD6]
      _ = (x, y) := Prod.ext (show h + 1 - (h + 1 - x) = x by ring1) (show k + 1 - (k + 1 - y) = y by ring1)
      _ = z := s7_2c.symm
  -- 8. lem:size-of-the-rectangle
  have s8 : ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).Finite := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle.size_of_the_rectangle (h := h) hH3 (k := k) hH4).1
  -- 9. lem:matched-by-a-turn, from D2, D3, D4, D5, 2, 4, 6, 7, 8
  exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MatchedByATurn.matched_by_a_turn (R := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) s8 (v := v) (Set.mapsTo_univ _ _) (g := g) s2 (p := p) hH1 (q := q) hH2 s6 s7)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.TheHalfTurn
