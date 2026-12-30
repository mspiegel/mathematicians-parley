module

public import Counting
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Basel.BinomialComplex
public import Parley.Proofs.Wiedijk.Basel.EqualImaginaryParts
public import Parley.Proofs.Wiedijk.Basel.SumInPairsOverARange
public import Parley.Proofs.Wiedijk.DeMoivre.DeMoivre

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.SineOfAnOddMultiple

lemma sine_of_an_odd_multiple (x : ℝ) (m : ℤ) (hH2 : 0 ≤ m) :
    Real.sin ((2 * (m : ℝ) + 1) * x) = Real.sin x * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (Real.cos x ^ 2) ^ (m - j) * (-(Real.sin x ^ 2)) ^ j.toNat : ℝ)) := by
  have hD1_kind : 0 < 2 * m + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * m) (mul_nonneg (by norm_num) (hH2)))
  set! N : ℤ := 2 * m + 1 with hD1
  have hD1_pos := hD1_kind
  set! q : ℝ := -(Real.sin x ^ 2) with hD2
  set! g : ℝ := Real.cos x ^ 2 with hD3
  set! v : ℂ := Complex.I * (Real.sin x : ℂ) with hD4
  -- 1. def:i
  have s1 : Complex.I * Complex.I = -1 := by exact Parley.Items.Stdlib.Numbers.def_i
  -- 2. calculation
  have s2 : v ^ 2 = (q : ℂ) := by
    calc v ^ 2 = (Complex.I * (Real.sin x : ℂ)) ^ 2 := by simp (disch := omega) only [hD4]
      _ = Complex.I * Complex.I * (Real.sin x : ℂ) ^ 2 := by ring1
      _ = -1 * (Real.sin x : ℂ) ^ 2 := congrArg (fun t : ℂ => t * (Real.sin x : ℂ) ^ 2) s1
      _ = -((Real.sin x : ℂ) ^ 2) := by ring1
      _ = (q : ℂ) := by simp (disch := omega) only [hD2]; push_cast; norm_num
  -- 3. proof
  have s3 : ∀ k : ℤ, k ∈ Finset.Icc 0 N → 0 ≤ N - k := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 3.1. mun:range-difference a := 0, n := N, from K1
    exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := N) (k := k) hK1)
  -- 4. proof
  have s4 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → 0 ≤ m - j := by
    intro j hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 4.1. mun:range-difference a := 0, n := m, from K2
    exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := j) hK2)
  -- 5. proof
  have s5 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → 2 * j ∈ Finset.Icc (0 : ℤ) N := by
    intro j hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    -- 5.1. mun:range-bounds, from K3
    have s5_1 : j ≤ m := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := m) (k := j) hK3)
    -- 5.2. inequalities
    have s5_2 : 2 * j + 1 ≤ 2 * m + 1 := by linarith only [s5_1]
    -- 5.3. inequalities, from 5.2
    have s5_3 : 2 * j ≤ 2 * m + 1 := by linarith only [s5_2]
    -- 5.4. substitute 2m + 1 = N (D1) into line 5.3
    have s5_4 : 2 * j ≤ N := Eq.subst (motive := (fun t : ℤ => 2 * j ≤ t)) hD1.symm s5_3
    -- 5.5. def:range0, from 5.4
    exact ((Parley.Items.Stdlib.Sums.def_range0 (k := 2 * j) (n := N) (le_of_lt hD1_pos))).mpr ⟨mul_nonneg (by norm_num) (le_trans (by norm_num) (Finset.mem_Icc.mp hK3).1), s5_4⟩
  -- 6. proof
  have s6 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → 2 * j + 1 ∈ Finset.Icc (0 : ℤ) N := by
    intro j hK4
    have hK4_bounds := Finset.mem_Icc.mp hK4
    -- 6.1. mun:range-bounds, from K4
    have s6_1 : j ≤ m := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := m) (k := j) hK4)
    -- 6.2. inequalities
    have s6_2 : 2 * j + 1 ≤ 2 * m + 1 := by linarith only [s6_1]
    -- 6.3. substitute 2m + 1 = N (D1) into line 6.2
    have s6_3 : 2 * j + 1 ≤ N := Eq.subst (motive := (fun t : ℤ => 2 * j + 1 ≤ t)) hD1.symm s6_2
    -- 6.4. def:range0, from 6.3
    exact ((Parley.Items.Stdlib.Sums.def_range0 (k := 2 * j + 1) (n := N) (le_of_lt hD1_pos))).mpr ⟨add_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (Finset.mem_Icc.mp hK4).1)) (by norm_num), s6_3⟩
  -- 7. proof
  have s7 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → 0 ≤ N - 2 * j := by
    intro j hK5
    have hK5_bounds := Finset.mem_Icc.mp hK5
    -- 7.1. instantiate j := j in line 5, from K5
    have s7_1 : 2 * j ∈ Finset.Icc (0 : ℤ) N := by exact (s5 j hK5)
    -- 7.2. instantiate k := 2j in line 3, from 7.1
    exact (s3 (2 * j) s7_1)
  set! f : ℤ → ℂ := fun k : ℤ => (LeanBridges.Counting.choose N k : ℂ) * (Real.cos x : ℂ) ^ (N - k) * v ^ k.toNat with hD5
  have r734_1 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → 0 ≤ N - 2 * j := by exact s7
  set! u : ℤ → ℝ := fun j : ℤ => (LeanBridges.Counting.choose N (2 * j) : ℝ) * Real.cos x ^ (N - 2 * j) * q ^ j.toNat with hD6
  set! w : ℤ → ℝ := fun j : ℤ => (LeanBridges.Counting.choose N (2 * j + 1) : ℝ) * g ^ (m - j) * q ^ j.toNat with hD7
  -- 8. proof
  -- what this block shows, Lean's types give
  -- 9. proof
  -- what this block shows, Lean's types give
  -- 10. proof
  -- what this block shows, Lean's types give
  -- 11. mun:function-into, from 8
  -- 12. mun:function-into, from 9
  -- 13. mun:function-into, from 10
  -- 14. proof
  have s14 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → f (2 * j) = (u j : ℂ) := by
    intro j hK9
    have hK9_bounds := Finset.mem_Icc.mp hK9
    -- 14.1. instantiate j := j in line 5, from K9
    have s14_1 : 2 * j ∈ Finset.Icc (0 : ℤ) N := by exact (s5 j hK9)
    -- 14.2. instantiate j := j in line 7, from K9
    have s14_2 : 0 ≤ N - 2 * j := by exact (s7 j hK9)
    -- 14.3. calculation
    have s14_3 : v ^ (2 * j).toNat = (q : ℂ) ^ j.toNat := by
      calc v ^ (2 * j).toNat = (v ^ 2) ^ j.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_power (a := v) (m := (2 : ℤ)) (by norm_num) (n := j) (le_trans (by norm_num) (Finset.mem_Icc.mp hK9).1))
        _ = (q : ℂ) ^ j.toNat := congrArg (fun t : ℂ => t ^ j.toNat) s2
    -- 14.4. D5, from 14.1
    have r794_1 : 0 ≤ N - 2 * j := by exact s14_2
    have s14_4 : f (2 * j) = (LeanBridges.Counting.choose N (2 * j) : ℂ) * (Real.cos x : ℂ) ^ (N - 2 * j) * v ^ (2 * j).toNat := by simp (disch := omega) only [hD5]
    -- 14.5. calculation
    have r798_1 : 2 * j ∈ Finset.Icc (0 : ℤ) N := by exact s14_1
    have r798_2 : 0 ≤ N - 2 * j := by exact s14_2
    have r798_3 : j ∈ Finset.Icc (0 : ℤ) m := by exact hK9
    calc f (2 * j) = (LeanBridges.Counting.choose N (2 * j) : ℂ) * (Real.cos x : ℂ) ^ (N - 2 * j) * v ^ (2 * j).toNat := s14_4
      _ = (LeanBridges.Counting.choose N (2 * j) : ℂ) * (Real.cos x : ℂ) ^ (N - 2 * j) * (q : ℂ) ^ j.toNat := congrArg (fun t : ℂ => (LeanBridges.Counting.choose N (2 * j) : ℂ) * (Real.cos x : ℂ) ^ (N - 2 * j) * t) s14_3
      _ = (u j : ℂ) := by simp (disch := omega) only [hD6]; push_cast; norm_num
  -- 15. proof
  have s15 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → f (2 * j + 1) = v * (w j : ℂ) := by
    intro j hK10
    have hK10_bounds := Finset.mem_Icc.mp hK10
    -- 15.1. instantiate j := j in line 6, from K10
    have s15_1 : 2 * j + 1 ∈ Finset.Icc (0 : ℤ) N := by exact (s6 j hK10)
    -- 15.2. instantiate j := j in line 4, from K10
    have s15_2 : 0 ≤ m - j := by exact (s4 j hK10)
    -- 15.3. instantiate k := 2j + 1 in line 3, from 15.1
    have s15_3 : 0 ≤ N - (2 * j + 1) := by exact (s3 (2 * j + 1) s15_1)
    -- 15.4. mun:power-of-power a := v, m := 2, n := j
    have s15_4 : v ^ (2 * j).toNat = (v ^ 2) ^ j.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_power (a := v) (m := (2 : ℤ)) (by norm_num) (n := j) (le_trans (by norm_num) (Finset.mem_Icc.mp hK10).1))
    -- 15.5. calculation
    have s15_5 : v ^ (2 * j + 1).toNat = (q : ℂ) ^ j.toNat * v := by
      calc v ^ (2 * j + 1).toNat = v ^ (2 * j).toNat * v := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := v) (m := 2 * j) (mul_nonneg (by norm_num) (le_trans (by norm_num) (Finset.mem_Icc.mp hK10).1)))
        _ = (v ^ 2) ^ j.toNat * v := congrArg (fun t : ℂ => t * v) s15_4
        _ = (q : ℂ) ^ j.toNat * v := congrArg (fun t : ℂ => t ^ j.toNat * v) s2
    -- 15.6. algebra, from D1
    have s15_6 : N - (2 * j + 1) = 2 * (m - j) := by
      simp only [hD1] at ⊢
      ring1
    -- 15.7. calculation
    have r834_1 : 0 ≤ m - j := by exact s15_2
    have r834_2 : 0 ≤ N - (2 * j + 1) := by exact s15_3
    have s15_7 : Real.cos x ^ (N - (2 * j + 1)) = g ^ (m - j) := by
      calc Real.cos x ^ (N - (2 * j + 1)) = Real.cos x ^ (2 * (m - j)) := by (have hyp := congrArg (fun t : ℤ => Real.cos x ^ t) s15_6; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = (Real.cos x ^ 2) ^ (m - j) := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_power_of_power (a := Real.cos x) (m := (2 : ℤ)) (by norm_num) (n := m - j) r834_1); simp only [parley_zpow_toNat (n := 2 * (m - j)) (h := mul_nonneg (by norm_num) (r834_1)), parley_zpow_toNat (n := m - j) (h := r834_1), Int.reduceToNat] at hyp ⊢; exact_mod_cast hyp)
        _ = g ^ (m - j) := by simp (disch := omega) only [hD3]
    -- 15.8. D5, from 15.1
    have r842_1 : 0 ≤ N - (2 * j + 1) := by exact s15_3
    have s15_8 : f (2 * j + 1) = (LeanBridges.Counting.choose N (2 * j + 1) : ℂ) * (Real.cos x : ℂ) ^ (N - (2 * j + 1)) * v ^ (2 * j + 1).toNat := by simp (disch := omega) only [hD5]
    -- 15.9. calculation
    have r846_1 : 0 ≤ N - (2 * j + 1) := by exact s15_3
    have r846_2 : 0 ≤ m - j := by exact s15_2
    have r846_3 : 2 * j + 1 ∈ Finset.Icc (0 : ℤ) N := by exact s15_1
    have r846_4 : j ∈ Finset.Icc (0 : ℤ) m := by exact hK10
    calc f (2 * j + 1) = (LeanBridges.Counting.choose N (2 * j + 1) : ℂ) * (Real.cos x : ℂ) ^ (N - (2 * j + 1)) * v ^ (2 * j + 1).toNat := s15_8
      _ = (LeanBridges.Counting.choose N (2 * j + 1) : ℂ) * (g : ℂ) ^ (m - j) * v ^ (2 * j + 1).toNat := by
          have e_w : (Real.cos x : ℂ) ^ (N - (2 * j + 1)) = (g : ℂ) ^ (m - j) := by have hyp := congrArg (fun x : ℝ => (x : ℂ)) s15_7; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℂ => (LeanBridges.Counting.choose N (2 * j + 1) : ℂ) * t * v ^ (2 * j + 1).toNat) e_w
      _ = (LeanBridges.Counting.choose N (2 * j + 1) : ℂ) * (g : ℂ) ^ (m - j) * ((q : ℂ) ^ j.toNat * v) := congrArg (fun t : ℂ => (LeanBridges.Counting.choose N (2 * j + 1) : ℂ) * (g : ℂ) ^ (m - j) * t) s15_5
      _ = v * ((LeanBridges.Counting.choose N (2 * j + 1) : ℂ) * (g : ℂ) ^ (m - j) * (q : ℂ) ^ j.toNat) := by
          simp only [parley_zpow_toNat (n := m - j) (h := r846_2)]
          ring_nf
      _ = v * (w j : ℂ) := by simp (disch := omega) only [hD7]; push_cast; norm_num
  -- 16. proof
  have s16 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → f (2 * j) + f (2 * j + 1) = (u j : ℂ) + v * (w j : ℂ) := by
    intro j hK11
    have hK11_bounds := Finset.mem_Icc.mp hK11
    -- 16.1. instantiate j := j in line 5, from K11
    have s16_1 : 2 * j ∈ Finset.Icc (0 : ℤ) N := by exact (s5 j hK11)
    -- 16.2. instantiate j := j in line 6, from K11
    have s16_2 : 2 * j + 1 ∈ Finset.Icc (0 : ℤ) N := by exact (s6 j hK11)
    -- 16.3. instantiate j := j in line 14, from K11
    have r870_1 : 2 * j ∈ Finset.Icc (0 : ℤ) N := by exact s16_1
    have s16_3 : f (2 * j) = (u j : ℂ) := by exact (s14 j hK11)
    -- 16.4. instantiate j := j in line 15, from K11
    have r874_1 : 2 * j + 1 ∈ Finset.Icc (0 : ℤ) N := by exact s16_2
    have s16_4 : f (2 * j + 1) = v * (w j : ℂ) := by exact (s15 j hK11)
    -- 16.5. calculation
    have r878_1 : 2 * j ∈ Finset.Icc (0 : ℤ) N := by exact s16_1
    have r878_2 : 2 * j + 1 ∈ Finset.Icc (0 : ℤ) N := by exact s16_2
    calc f (2 * j) + f (2 * j + 1) = (u j : ℂ) + f (2 * j + 1) := congrArg (fun t : ℂ => t + f (2 * j + 1)) s16_3
      _ = (u j : ℂ) + v * (w j : ℂ) := congrArg (fun t : ℂ => (u j : ℂ) + t) s16_4
  -- 17. proof
  -- what this block shows, Lean's types give
  -- 18. proof
  -- what this block shows, Lean's types give
  -- 19. lem:binomial-complex x := cos(x), y := v, n := N, from D5
  have s19 : ((Real.cos x : ℂ) + v) ^ N.toNat = (∑ k ∈ Finset.Icc (0 : ℤ) N, (f k : ℂ)) := by exact (Parley.Proofs.Wiedijk.Basel.BinomialComplex.binomial_complex (x := (Real.cos x : ℂ)) (y := v) (n := N) (le_of_lt hD1_pos))
  -- 20. lem:sum-in-pairs-over-a-range t := f, from D1, 11
  have s20 : (∑ k ∈ Finset.Icc (0 : ℤ) N, (f k : ℂ)) = (∑ j ∈ Finset.Icc (0 : ℤ) m, (f (2 * j) + f (2 * j + 1) : ℂ)) := by exact (Parley.Proofs.Wiedijk.Basel.SumInPairsOverARange.sum_in_pairs_over_a_range (m := m) hH2 (t := f))
  -- 21. proof
  -- what this block shows, Lean's types give
  -- 22. mun:sum-scaled-complex a := 0, b := m, c := v, t := w
  have s22 : v * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((w j : ℂ) : ℂ)) = (∑ j ∈ Finset.Icc (0 : ℤ) m, (v * (w j : ℂ) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled_complex (t := (fun x : ℤ => ((w (x : ℤ) : ℝ) : ℂ))) (a := (0 : ℤ)) (b := m) (c := v))
  -- 23. calculation
  have s23 : ((Real.cos x : ℂ) + v) ^ N.toNat = (∑ j ∈ Finset.Icc (0 : ℤ) m, ((u j : ℂ) : ℂ)) + v * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((w j : ℂ) : ℂ)) := by
    calc ((Real.cos x : ℂ) + v) ^ N.toNat = (∑ k ∈ Finset.Icc (0 : ℤ) N, (f k : ℂ)) := s19
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, (f (2 * j) + f (2 * j + 1) : ℂ)) := s20
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, ((u j : ℂ) + v * (w j : ℂ) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun j : ℤ => f (2 * j) + f (2 * j + 1))) (u := (fun j : ℤ => (u j : ℂ) + v * (w j : ℂ))) (a := (0 : ℤ)) (b := m) s16)
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, ((u j : ℂ) : ℂ)) + (∑ j ∈ Finset.Icc (0 : ℤ) m, (v * (w j : ℂ) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_add_complex (t := (fun x : ℤ => ((u (x : ℤ) : ℝ) : ℂ))) (u := (fun j : ℤ => v * (w j : ℂ))) (a := (0 : ℤ)) (b := m))
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, ((u j : ℂ) : ℂ)) + v * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((w j : ℂ) : ℂ)) := congrArg (fun t : ℂ => (∑ j ∈ Finset.Icc (0 : ℤ) m, ((u j : ℂ) : ℂ)) + t) s22.symm
  -- 24. mun:sum-real a := 0, b := m, from 12
  -- 25. mun:sum-real a := 0, b := m, from 13
  -- 26. thm:de-moivre n := N
  have s26 : ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ)) ^ N.toNat = (Real.cos ((N : ℝ) * x) : ℂ) + Complex.I * (Real.sin ((N : ℝ) * x) : ℂ) := by exact (Parley.Proofs.Wiedijk.DeMoivre.DeMoivre.de_moivre (x := x) (n := N) (le_of_lt hD1_pos))
  -- 27. calculation
  have s27 : (Real.cos ((N : ℝ) * x) : ℂ) + Complex.I * (Real.sin ((N : ℝ) * x) : ℂ) = (∑ j ∈ Finset.Icc (0 : ℤ) m, ((u j : ℂ) : ℂ)) + Complex.I * ((Real.sin x : ℂ) * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((w j : ℂ) : ℂ))) := by
    calc (Real.cos ((N : ℝ) * x) : ℂ) + Complex.I * (Real.sin ((N : ℝ) * x) : ℂ) = ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ)) ^ N.toNat := s26.symm
      _ = ((Real.cos x : ℂ) + v) ^ N.toNat := by simp (disch := omega) only [hD4]
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, ((u j : ℂ) : ℂ)) + v * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((w j : ℂ) : ℂ)) := s23
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, ((u j : ℂ) : ℂ)) + Complex.I * (Real.sin x : ℂ) * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((w j : ℂ) : ℂ)) := by simp (disch := omega) only [hD4]
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, ((u j : ℂ) : ℂ)) + Complex.I * ((Real.sin x : ℂ) * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((w j : ℂ) : ℂ))) := by ring1
  -- 28. lem:equal-imaginary-parts a := cos(N·x), b := sin(N·x), c := Σ(j = 0 to m) u(j), d := sin(x)·(Σ(j = 0 to m) w(j)), from 27
  have s28 : Real.sin ((N : ℝ) * x) = Real.sin x * (∑ j ∈ Finset.Icc (0 : ℤ) m, (w j : ℝ)) := by exact (Parley.Proofs.Wiedijk.Basel.EqualImaginaryParts.equal_imaginary_parts (a := Real.cos ((N : ℝ) * x)) (b := Real.sin ((N : ℝ) * x)) (c := ∑ j ∈ Finset.Icc (0 : ℤ) m, (u j : ℝ)) (d := Real.sin x * (∑ j ∈ Finset.Icc (0 : ℤ) m, (w j : ℝ))) (by (have hyp := s27; push_cast at hyp ⊢; exact hyp)))
  -- 29. restate D1, D2, D3, D7, 28
  (have hyp := s28; simp only [hD1, hD2, hD3, hD7] at hyp ⊢; push_cast at hyp ⊢; exact hyp)

end Parley.Proofs.Wiedijk.Basel.SineOfAnOddMultiple
