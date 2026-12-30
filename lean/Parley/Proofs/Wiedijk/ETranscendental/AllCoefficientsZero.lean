module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.ETranscendental.ConstantTermZero

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.AllCoefficientsZero

lemma all_coefficients_zero :
    (∀ n : ℤ, 0 ≤ n → (∀ a : ℤ → ℤ, Set.MapsTo a {n : ℤ | 0 ≤ n} (Set.univ : Set ℤ) → (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) = 0 → (∀ k : ℤ, k ∈ Finset.Icc 0 n → a k = 0))) := by
  -- the theorem. induction on n starting at 0
  intro n h_n
  replace h_n : 0 ≤ n := by omega
  induction n, h_n using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. proof
    intro a hK1
    intro hA1
    -- 1.1. lem:constant-term-zero d := 0, from A1
    have s1_1 : a 0 = 0 := by exact (Parley.Proofs.Wiedijk.ETranscendental.ConstantTermZero.constant_term_zero (d := (0 : ℤ)) (by norm_num) (a := a) hA1)
    -- 1.2. proof
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 1.2.1. inequalities, from K2
    have s1_2_1 : 0 ≤ k := by linarith only [(Finset.mem_Icc.mp hK2).1]
    -- 1.2.2. mun:range-bounds a := 0, b := 0, from K2
    have s1_2_2 : k ≤ 0 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := (0 : ℤ)) (k := k) hK2)
    -- 1.2.3. antisymmetry, from 1.2.1, 1.2.2
    have s1_2_3 : k = 0 := le_antisymm s1_2_2 s1_2_1
    -- 1.2.4. substitute k = 0 (line 1.2.3) into line 1.1
    exact Eq.subst (motive := (fun t : ℤ => a t = 0)) s1_2_3.symm s1_1
  | succ n hK hIH =>
    intro a hK3
    intro hA2
    -- 2. lem:constant-term-zero d := n + 1, from A2
    have s2 : a 0 = 0 := by exact (Parley.Proofs.Wiedijk.ETranscendental.ConstantTermZero.constant_term_zero (d := n + 1) (add_nonneg (hK) (by norm_num)) (a := a) hA2)
    set! b : ℤ → ℤ := fun k : ℤ => a (k + 1) with hD3
    -- 3. membership, from D3, K3
    -- 4. mun:function-into, from 3
    -- 5. mun:sum-first n := n + 1
    have s5 : (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) = (a 0 : ℝ) * Real.exp (0 : ℝ) + (∑ k ∈ Finset.Icc (0 + 1 : ℤ) (n + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) := by
      have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (n + 1), ((a b : ℝ) * Real.exp (b : ℝ) : ℝ)) = (a 0 : ℝ) * Real.exp (0 : ℝ) + (∑ b ∈ Finset.Icc (0 + 1 : ℤ) (n + 1), ((a b : ℝ) * Real.exp (b : ℝ) : ℝ)) := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_sum_first (t := (fun k : ℤ => (a k : ℝ) * Real.exp (k : ℝ))) (n := n + 1) (add_nonneg (hK) (by norm_num)))); push_cast at hyp ⊢; exact hyp)
      exact hI
    -- 6. algebra
    have s6 : ∀ k : ℤ, k ∈ Finset.Icc (0 + 1) (n + 1) → (a (k - 1 + 1) : ℝ) * Real.exp ((k : ℝ) - 1 + 1) = (a k : ℝ) * Real.exp (k : ℝ) := by
      refine (show (∀ k : ℤ, k ∈ Finset.Icc (0 + 1) (n + 1) → (a (k - 1 + 1) : ℝ) * Real.exp ((k : ℝ) - 1 + 1) = (a k : ℝ) * Real.exp (k : ℝ)) ↔ (∀ k : ℤ, k ∈ Finset.Icc 1 (n + 1) → (a (k - 1 + 1) : ℝ) * Real.exp ((k : ℝ) - 1 + 1) = (a k : ℝ) * Real.exp (k : ℝ)) by simp only [zero_add]).mpr ?_
      intro k h_k; rw [show (a (k - 1 + 1) : ℝ) = (a k : ℝ) by ring_nf, show Real.exp ((k : ℝ) - 1 + 1) = Real.exp (k : ℝ) by ring_nf]
    -- 7. membership, from K3
    -- 8. proof
    -- what this block shows, Lean's types give
    -- 9. proof
    have s9 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → Real.exp (1 : ℝ) * ((b k : ℝ) * Real.exp (k : ℝ)) = (a (k + 1) : ℝ) * Real.exp ((k : ℝ) + 1) := by
      intro k hK5
      have hK5_bounds := Finset.mem_Icc.mp hK5
      -- 9.1. mun:exp-sum a := k, b := 1
      have s9_1 : Real.exp ((k : ℝ) + 1) = Real.exp (k : ℝ) * Real.exp (1 : ℝ) := by (have hyp := (Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := (k : ℂ)) (b := (1 : ℂ))); simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_intCast, ← Complex.ofReal_one] at hyp; exact_mod_cast hyp)
      -- 9.2. calculation
      calc Real.exp (1 : ℝ) * ((b k : ℝ) * Real.exp (k : ℝ)) = Real.exp (1 : ℝ) * ((a (k + 1) : ℝ) * Real.exp (k : ℝ)) := by simp (disch := omega) only [hD3]
        _ = (a (k + 1) : ℝ) * (Real.exp (k : ℝ) * Real.exp (1 : ℝ)) := by ring1
        _ = (a (k + 1) : ℝ) * Real.exp ((k : ℝ) + 1) := congrArg (fun t : ℝ => (a (k + 1) : ℝ) * t) s9_1.symm
    -- 10. calculation
    have s10 : Real.exp (1 : ℝ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℝ) * Real.exp (k : ℝ) : ℝ)) = 0 := by
      calc Real.exp (1 : ℝ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℝ) * Real.exp (k : ℝ) : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (Real.exp (1 : ℝ) * ((b k : ℝ) * Real.exp (k : ℝ)) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled (t := (fun k : ℤ => (b k : ℝ) * Real.exp (k : ℝ))) (a := (0 : ℤ)) (b := n) (c := Real.exp (1 : ℝ)))
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a (k + 1) : ℝ) * Real.exp ((k : ℝ) + 1) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => Real.exp (1 : ℝ) * ((b k : ℝ) * Real.exp (k : ℝ)))) (u := (fun k : ℤ => (a (k + 1) : ℝ) * Real.exp ((k : ℝ) + 1))) (a := (0 : ℤ)) (b := n) s9)
        _ = (∑ k ∈ Finset.Icc (0 + 1 : ℤ) (n + 1), ((a (k - 1 + 1) : ℝ) * Real.exp ((k : ℝ) - 1 + 1) : ℝ)) := by
            have hI : (∑ c ∈ Finset.Icc (0 : ℤ) n, ((a (c + 1) : ℝ) * Real.exp ((c : ℝ) + 1) : ℝ)) = (∑ d ∈ Finset.Icc (0 + 1 : ℤ) (n + 1), ((a (d - 1 + 1) : ℝ) * Real.exp ((d : ℝ) - 1 + 1) : ℝ)) := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_sum_shift (t := (fun k : ℤ => (a (k + 1) : ℝ) * Real.exp ((k : ℝ) + 1))) (a := (0 : ℤ)) (b := n) (c := (1 : ℤ)))); push_cast at hyp ⊢; exact hyp)
            exact hI
        _ = (∑ k ∈ Finset.Icc (0 + 1 : ℤ) (n + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (a (k - 1 + 1) : ℝ) * Real.exp ((k : ℝ) - 1 + 1))) (u := (fun k : ℤ => (a k : ℝ) * Real.exp (k : ℝ))) (a := (0 + 1 : ℤ)) (b := n + 1) s6)
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) := by
            refine (show (∑ k ∈ Finset.Icc (0 + 1 : ℤ) (n + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) ↔ (∑ k ∈ Finset.Icc (1 : ℤ) (n + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) by simp only [zero_add]).mpr ?_
            have s2_w : (a 0 : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s2; push_cast at hyp ⊢; linear_combination hyp
            linear_combination (norm := ring_nf) (-Real.exp (0 : ℝ)) * s2_w + (-1) * s5
        _ = 0 := hA2
    -- 11. mun:zero-product x := exp(1), y := Σ(k = 0 to n) b(k)·exp(k), from 4, 10
    have s11 : Real.exp (1 : ℝ) = 0 ∨ (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℝ) * Real.exp (k : ℝ) : ℝ)) = 0 := by exact ((Parley.Items.Stdlib.Numbers.mun_zero_product (x := Real.exp (1 : ℝ)) (y := ∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℝ) * Real.exp (k : ℝ) : ℝ)))).mp s10
    -- 12. mun:exp-positive x := 1
    have s12 : Real.exp (1 : ℝ) > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := (1 : ℝ)))
    -- 13. inequalities
    have s13 : Real.exp (1 : ℝ) ≠ 0 := ne_of_gt (by linarith only [s12])
    -- 14. mun:disjunctive-syllogism-left P := exp(1) = 0, from 11, 13
    have s14 : (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℝ) * Real.exp (k : ℝ) : ℝ)) = 0 := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := Real.exp (1 : ℝ) = 0) (Q := (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℝ) * Real.exp (k : ℝ) : ℝ)) = 0) s11 s13)
    -- 15. instantiate a := b in IH, from 4, 14
    have s15 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → b k = 0 := by exact (hIH b (Set.mapsTo_univ _ _) s14)
    -- 16. proof
    intro k hK6
    have hK6_bounds := Finset.mem_Icc.mp hK6
    -- 16.1. def:nat0 n := k
    have s16_1 : 0 < k ∨ k = 0 := by
      have hI : 0 < k ∨ k = 0 := by (have hyp := (((Parley.Items.Stdlib.Numbers.def_nat0 (n := k))).mp ⟨k, le_trans (by norm_num) (Finset.mem_Icc.mp hK6).1, rfl⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
      exact hI
    -- 16.2. cases, from 16.1
    rcases s16_1 with hC1 | hC2
    · skip
      -- 16.2.1. mun:range-bounds a := 0, b := n + 1, from K6
      have s16_2_1 : k ≤ n + 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := n + 1) (k := k) hK6)
      -- 16.2.2. inequalities
      have s16_2_2 : k - 1 ≤ n := by linarith only [s16_2_1]
      -- 16.2.3. inequalities, from C1
      have s16_2_3 : 0 ≤ k - 1 := by linarith only [hC1]
      -- 16.2.4. def:range-between k := k − 1, a := 0, b := n, from 16.2.2, 16.2.3
      have s16_2_4 : k - 1 ∈ Finset.Icc (0 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := k - 1) (a := (0 : ℤ)) (b := n))).mpr ⟨s16_2_3, s16_2_2⟩
      -- 16.2.5. mun:nat-minus-one n := k, from C1
      have s16_2_5 : 0 ≤ k - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := k) hC1)
      -- 16.2.6. instantiate k := k − 1 in line 15, from 16.2.4
      have s16_2_6 : b (k - 1) = 0 := by exact (s15 (k - 1) s16_2_4)
      -- 16.2.7. algebra, from D3, 16.2.6
      have r2881_1 : 0 ≤ k - 1 := by exact s16_2_5
      simp only [hD3] at s16_2_6
      linear_combination (norm := (rw [show a (k - 1 + 1) = a k by ring_nf]; ring1)) s16_2_6
    · skip
      -- 16.2.8. substitute k = 0 (C2) into line 2
      exact Eq.subst (motive := (fun t : ℤ => a t = 0)) hC2.symm s2

end Parley.Proofs.Wiedijk.ETranscendental.AllCoefficientsZero
