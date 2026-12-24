module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.RelationShrinks

lemma relation_shrinks (n : ℤ) (hH1 : 0 ≤ n) (a : ℤ → ℤ) (p : ℤ) (hH3 : 0 < p) (A : ℤ) (E : ℝ) (hH6 : E ≥ 0) (hH7 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → (∃ N : ℤ, abs ((p : ℝ) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ E)) :
    (∀ m : ℤ, 0 ≤ m → m ≤ n → (∃ Z : ℤ, abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - (∑ k ∈ Finset.Icc (0 : ℤ) m, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) m, (abs (a k : ℝ) : ℝ)) * E)) := by
  -- the theorem. induction on m starting at 0
  intro m h_m
  replace h_m : 0 ≤ m := by omega
  induction m, h_m using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. proof
    intro hA1
    -- 1.1. mun:sum-single a := 0, from H2
    have s1_1 : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) = (a 0 : ℝ) * Real.exp (0 : ℝ) := by
      have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((a b : ℝ) * Real.exp (b : ℝ) : ℝ)) = (a 0 : ℝ) * Real.exp (0 : ℝ) := by (have h := ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => (a k : ℝ) * Real.exp (k : ℝ))) (a := (0 : ℤ)))); push_cast at h ⊢; exact h)
      exact hI
    -- 1.2. mun:sum-single a := 0, from H2
    have s1_2 : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (abs (a k) : ℤ)) = abs (a 0) := by exact (Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => abs (a k))) (a := (0 : ℤ)))
    -- 1.3. real arithmetic
    have s1_3 : Real.exp (0 : ℝ) = 1 := by
      have hv1 : Real.exp (0 : ℝ) = 1 := by rw [Real.exp_zero]
      linear_combination hv1
    -- 1.4. mun:abs-nonneg x := a(0), from H2
    have s1_4 : abs (a 0) ≥ 0 := by
      have hI : abs (a 0) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (a 0 : ℂ))))
      exact hI
    -- 1.5. mun:product-nonneg x := |a(0)|, y := E, from H6, 1.4
    have s1_5 : abs (a 0 : ℝ) * E ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := abs (a 0 : ℝ)) (y := E) (by exact_mod_cast s1_4) hH6)
    -- 1.6. algebra
    have s1_6 : a 0 * A + p * 0 - a 0 * 1 * A = 0 := by
      refine (show a 0 * A + p * 0 - a 0 * 1 * A = 0 ↔ a 0 * A + p * 0 - a 0 * A = 0 by simp only [mul_one]).mpr ?_
      ring1
    -- 1.7. calculation
    have s1_7 : abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * 0 - (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (abs (a k : ℝ) : ℝ)) * E := by
      calc abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * 0 - (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) = abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * 0 - (a 0 : ℝ) * Real.exp (0 : ℝ) * (A : ℝ)) := congrArg (fun t : ℝ => abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * 0 - t * (A : ℝ))) s1_1
        _ = abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * 0 - (a 0 : ℝ) * 1 * (A : ℝ)) := congrArg (fun t : ℝ => abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * 0 - (a 0 : ℝ) * t * (A : ℝ))) s1_3
        _ = abs 0 := by
            have e_w : (a 0 : ℝ) * (A : ℝ) + (p : ℝ) * 0 - (a 0 : ℝ) * 1 * (A : ℝ) = 0 := by have h := congrArg (fun x : ℤ => (x : ℝ)) s1_6; push_cast at h ⊢; linear_combination h
            exact congrArg (fun t : ℝ => abs t) e_w
        _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
        _ ≤ abs (a 0 : ℝ) * E := s1_5
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (abs (a k : ℝ) : ℝ)) * E := by
            have e_w : abs (a 0 : ℝ) = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (abs (a k : ℝ) : ℝ)) := by have h := congrArg (fun x : ℤ => (x : ℝ)) s1_2.symm; push_cast at h ⊢; linear_combination h
            exact congrArg (fun t : ℝ => t * E) e_w
    -- 1.8. exhibit, from 1.7
    exact ⟨(0 : ℤ), by simpa only [Int.cast_zero] using s1_7⟩
  | succ m hK hIH =>
    intro hA2
    -- 2. inequalities
    have s2 : m ≤ m + 1 := by linarith
    -- 3. transitivity, from 2, A2
    have s3 : m ≤ n := by exact le_trans s2 hA2
    -- 4. mun:modus-ponens P := m ≤ n, from IH, 3
    have s4 : ∃ Z : ℤ, abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - (∑ k ∈ Finset.Icc (0 : ℤ) m, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) m, (abs (a k : ℝ) : ℝ)) * E := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := m ≤ n) (Q := ∃ Z : ℤ, abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - (∑ k ∈ Finset.Icc (0 : ℤ) m, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) m, (abs (a k : ℝ) : ℝ)) * E) hIH s3)
    -- 5. obtain Z from line 4
    obtain ⟨Z, s5⟩ := s4
    -- 6. def:range-between a := 1, b := n
    have r2327_1 : 1 ≤ m + 1 := by linarith only [hK]
    have r2327_2 : m + 1 ≤ n := by exact hA2
    have s6 : m + 1 ∈ Finset.Icc (1 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := m + 1) (a := (1 : ℤ)) (b := n))).mpr ⟨r2327_1, r2327_2⟩
    -- 7. instantiate k := m + 1 in H7, from 6
    have s7 : ∃ N : ℤ, abs ((p : ℝ) * (N : ℝ) - Real.exp ((m : ℝ) + 1) * (A : ℝ)) ≤ E := by (have h := (hH7 (m + 1) s6); push_cast at h ⊢; exact h)
    -- 8. obtain N from line 7
    obtain ⟨N, s8⟩ := s7
    -- 9. membership, from H2
    -- 10. mun:abs-real x := a(k), from H2
    set S : ℝ := ∑ k ∈ Finset.Icc (0 : ℤ) m, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ) with hD3
    set W : ℝ := ∑ k ∈ Finset.Icc (0 : ℤ) m, (abs (a k : ℝ) : ℝ) with hD4
    set b : ℤ := a (m + 1) with hD5
    -- 11. calculation
    have s11 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) = S + (b : ℝ) * Real.exp ((m : ℝ) + 1) := by
      calc (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) + (a (m + 1) : ℝ) * Real.exp ((m : ℝ) + 1) := by
            have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (m + 1), ((a b : ℝ) * Real.exp (b : ℝ) : ℝ)) = (∑ b ∈ Finset.Icc (0 : ℤ) m, ((a b : ℝ) * Real.exp (b : ℝ) : ℝ)) + (a (m + 1) : ℝ) * Real.exp ((m : ℝ) + 1) := by (have h := ((Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => (a k : ℝ) * Real.exp (k : ℝ))) (n := m) hK)); push_cast at h ⊢; exact h)
            exact hI
        _ = S + (b : ℝ) * Real.exp ((m : ℝ) + 1) := by simp only [hD3, hD5] at ⊢
    -- 12. calculation
    have s12 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (abs (a k : ℝ) : ℝ)) = W + abs (b : ℝ) := by
      calc (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (abs (a k : ℝ) : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (abs (a k : ℝ) : ℝ)) + abs (a (m + 1) : ℝ) := by exact (Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => abs (a k : ℝ))) (n := m) hK)
        _ = W + abs (a (m + 1) : ℝ) := by simp (disch := omega) only [hD4]
        _ = W + abs (b : ℝ) := by simp (disch := omega) only [hD5]
    set u : ℝ := (a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - S * (A : ℝ) with hD6
    set v : ℝ := (p : ℝ) * (N : ℝ) - Real.exp ((m : ℝ) + 1) * (A : ℝ) with hD7
    -- 13. restate D3, D4, D6, 5
    have s13 : abs u ≤ W * E := by exact s5
    -- 14. restate D7, 8
    have s14 : abs v ≤ E := by exact s8
    -- 15. mun:abs-nonneg x := b
    have s15 : abs b ≥ 0 := by
      have hI : abs b ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (b : ℂ))))
      exact hI
    -- 16. mun:multiply-le-nonneg x := |v|, y := E, c := |b|, from 14, 15
    have s16 : abs v * abs (b : ℝ) ≤ E * abs (b : ℝ) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := abs v) (y := E) (c := abs (b : ℝ)) s14 (by exact_mod_cast s15))
    -- 17. mun:abs-product x := b, y := v
    have s17 : abs ((b : ℝ) * v) = abs (b : ℝ) * abs v := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := (b : ℝ)) (y := v))
    -- 18. calculation
    have s18 : abs ((b : ℝ) * v) ≤ E * abs (b : ℝ) := by
      calc abs ((b : ℝ) * v) = abs (b : ℝ) * abs v := s17
        _ = abs v * abs (b : ℝ) := by ring1
        _ ≤ E * abs (b : ℝ) := s16
    -- 19. inequalities, from 13, 18
    have s19 : abs u + abs ((b : ℝ) * v) ≤ W * E + E * abs (b : ℝ) := by linarith only [s13, s18]
    -- 20. algebra, from D6, D7
    have s20 : (a 0 : ℝ) * (A : ℝ) + (p : ℝ) * ((Z : ℝ) + (b : ℝ) * (N : ℝ)) - (S + (b : ℝ) * Real.exp ((m : ℝ) + 1)) * (A : ℝ) = u + (b : ℝ) * v := by
      simp only [hD6, hD7] at ⊢
      push_cast at ⊢
      ring1
    -- 21. calculation
    have s21 : abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * ((Z : ℝ) + (b : ℝ) * (N : ℝ)) - (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (abs (a k : ℝ) : ℝ)) * E := by
      calc abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * ((Z : ℝ) + (b : ℝ) * (N : ℝ)) - (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) = abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * ((Z : ℝ) + (b : ℝ) * (N : ℝ)) - (S + (b : ℝ) * Real.exp ((m : ℝ) + 1)) * (A : ℝ)) := congrArg (fun t : ℝ => abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * ((Z : ℝ) + (b : ℝ) * (N : ℝ)) - t * (A : ℝ))) s11
        _ = abs (u + (b : ℝ) * v) := congrArg (fun t : ℝ => abs t) s20
        _ ≤ abs u + abs ((b : ℝ) * v) := by exact (Parley.Items.Stdlib.Numbers.thm_triangle_inequality (a := u) (b := (b : ℝ) * v))
        _ ≤ W * E + E * abs (b : ℝ) := s19
        _ = (W + abs (b : ℝ)) * E := by ring1
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (abs (a k : ℝ) : ℝ)) * E := congrArg (fun t : ℝ => t * E) s12.symm
    -- 22. exhibit, from 21
    exact ⟨Z + b * N, by (have h := s21; push_cast at h ⊢; exact h)⟩

end Parley.Proofs.Wiedijk.ETranscendental.RelationShrinks
