module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Leibniz.IntegralBounds
public import Parley.Proofs.Wiedijk.Leibniz.IntegralOfArctanDerivative
public import Parley.Proofs.Wiedijk.Leibniz.IntegralRecurrence

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.SeriesRemainder

lemma series_remainder :
    (∀ n : ℤ, 0 ≤ n → Real.pi / 4 - (∑ j ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ j.toNat / (2 * (j : ℝ) + 1) : ℝ)) = (-1) ^ (n + 1).toNat * (∫ t in 0..1, (t ^ (2 * (n + 1)).toNat / (1 + t ^ 2) : ℝ))) := by
  -- 1. membership
  have r735_1 : ∀ j : ℤ, 0 ≤ j → 0 < 2 * j + 1 := by intro j h_j; (exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * j) (mul_nonneg (by norm_num) (h_j))))
  -- 2. induction on n starting at 0
  intro n h_n
  replace h_n : 0 ≤ n := by omega
  induction n, h_n using LeanBridges.Functions.le_induction with
  | base =>
    -- 2.1. calculation
    have s2_1 : (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat / (2 * (j : ℚ) + 1) : ℚ)) = 1 := by
      calc (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat / (2 * (j : ℚ) + 1) : ℚ)) = (-1) ^ 0 / (2 * 0 + 1) := by
            have hI : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ k.toNat / (2 * (k : ℚ) + 1) : ℚ)) = (-1) ^ 0 / (2 * 0 + 1) := by (have h := ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun j : ℤ => (-1) ^ j.toNat / (2 * (j : ℚ) + 1))) (a := (0 : ℤ)))); push_cast at h ⊢; exact h)
            exact hI
        _ = 1 := by norm_num
    -- 2.2. lem:integral-recurrence n := 0
    have s2_2 : (∫ t in 0..1, (t ^ (2 * 1) / (1 + t ^ 2) : ℝ)) = 1 / (2 * 0 + 1) - (∫ t in 0..1, (t ^ (2 * 0) / (1 + t ^ 2) : ℝ)) := by
      have hI : (∫ t in 0..1, (t ^ (2 * (0 + 1)) / (1 + t ^ 2) : ℝ)) = 1 / (2 * 0 + 1) - (∫ t in 0..1, (t ^ (2 * 0) / (1 + t ^ 2) : ℝ)) := by (have h := ((Parley.Proofs.Wiedijk.Leibniz.IntegralRecurrence.integral_recurrence (n := (0 : ℤ)) (by norm_num))); push_cast at h ⊢; exact h)
      simpa only [zero_add] using hI
    -- 2.3. substitute
    have s2_3 : (∫ t in 0..1, (t ^ (2 * 1) / (1 + t ^ 2) : ℝ)) = 1 / (2 * 0 + 1) - Real.pi / 4 := by
      have c1 : (∫ t in 0..1, (t ^ (2 * 0) / (1 + t ^ 2) : ℝ)) = Real.pi / 4 := by exact Parley.Proofs.Wiedijk.Leibniz.IntegralOfArctanDerivative.integral_of_arctan_derivative
      have row1 : (∫ t in 0..1, (t ^ (2 * 1) / (1 + t ^ 2) : ℝ)) = 1 / (2 * 0 + 1) - Real.pi / 4 := Eq.subst (motive := (fun u : ℝ => (∫ t in 0..1, (t ^ (2 * 1) / (1 + t ^ 2) : ℝ)) = 1 / (2 * 0 + 1) - u)) c1 s2_2
      exact row1
    -- 2.4. calculation
    have s2_4 : Real.pi / 4 - (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat / (2 * (j : ℝ) + 1) : ℝ)) = -1 * (∫ t in 0..1, (t ^ (2 * 1) / (1 + t ^ 2) : ℝ)) := by
      calc Real.pi / 4 - (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat / (2 * (j : ℝ) + 1) : ℝ)) = Real.pi / 4 - 1 := by
            have e_w : (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat / (2 * (j : ℝ) + 1) : ℝ)) = 1 := by have h := congrArg (fun x : ℚ => (x : ℝ)) s2_1; push_cast at h ⊢; linear_combination h
            exact congrArg (fun t : ℝ => Real.pi / 4 - t) e_w
        _ = -1 * (∫ t in 0..1, (t ^ (2 * 1) / (1 + t ^ 2) : ℝ)) := by linear_combination (norm := (field)) ((16) / (((4 : ℝ)) * ((4 : ℝ)))) * s2_3
    simpa only [zero_add, pow_one, Int.reduceAdd, Int.reduceMul, Int.reduceToNat, Nat.reduceAdd, Nat.reduceMul, Int.cast_zero] using s2_4
  | succ n hK hIH =>
    -- 2.5. mun:sum-last, from 1
    have r767_1 : 0 < 2 * (n + 1) + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * (n + 1)) (mul_nonneg (by norm_num) (add_nonneg (hK) (by norm_num))))
    have s2_5 : (∑ j ∈ Finset.Icc (0 : ℤ) (n + 1), ((-1) ^ j.toNat / (2 * (j : ℚ) + 1) : ℚ)) = (∑ j ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ j.toNat / (2 * (j : ℚ) + 1) : ℚ)) + (-1) ^ (n + 1).toNat / (2 * ((n : ℚ) + 1) + 1) := by
      have hI : (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((-1) ^ k.toNat / (2 * (k : ℚ) + 1) : ℚ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (2 * (k : ℚ) + 1) : ℚ)) + (-1) ^ (n + 1).toNat / (2 * ((n : ℚ) + 1) + 1) := by (have h := ((Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun j : ℤ => (-1) ^ j.toNat / (2 * (j : ℚ) + 1))) (n := n) hK)); push_cast at h ⊢; exact h)
      exact hI
    -- 2.6. lem:integral-recurrence n := n + 1
    have r771_1 : 0 < 2 * (n + 1) + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * (n + 1)) (mul_nonneg (by norm_num) (add_nonneg (hK) (by norm_num))))
    have s2_6 : (∫ t in 0..1, (t ^ (2 * (n + 1 + 1)).toNat / (1 + t ^ 2) : ℝ)) = 1 / (2 * ((n : ℝ) + 1) + 1) - (∫ t in 0..1, (t ^ (2 * (n + 1)).toNat / (1 + t ^ 2) : ℝ)) := by
      have hI : (∫ t in 0..1, (t ^ (2 * (n + 1 + 1)).toNat / (1 + t ^ 2) : ℝ)) = 1 / (2 * ((n : ℝ) + 1) + 1) - (∫ t in 0..1, (t ^ (2 * (n + 1)).toNat / (1 + t ^ 2) : ℝ)) := by (have h := ((Parley.Proofs.Wiedijk.Leibniz.IntegralRecurrence.integral_recurrence (n := n + 1) (add_nonneg (hK) (by norm_num)))); push_cast at h ⊢; exact h)
      exact hI
    -- 2.7. mun:exponent-step a := −1, m := n + 1
    have s2_7 : ((-1) ^ (n + 1 + 1).toNat : ℤ) = (-1) ^ (n + 1).toNat * -1 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (-1 : ℤ)) (m := n + 1) (add_nonneg (hK) (by norm_num)))
    -- 2.8. calculation
    have r778_2 : 0 < 2 * (n + 1) + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * (n + 1)) (mul_nonneg (by norm_num) (add_nonneg (hK) (by norm_num))))
    calc Real.pi / 4 - (∑ j ∈ Finset.Icc (0 : ℤ) (n + 1), ((-1) ^ j.toNat / (2 * (j : ℝ) + 1) : ℝ)) = Real.pi / 4 - ((∑ j ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ j.toNat / (2 * (j : ℝ) + 1) : ℝ)) + (-1) ^ (n + 1).toNat / (2 * ((n : ℝ) + 1) + 1)) := by
          have e_w : (∑ j ∈ Finset.Icc (0 : ℤ) (n + 1), ((-1) ^ j.toNat / (2 * (j : ℝ) + 1) : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ j.toNat / (2 * (j : ℝ) + 1) : ℝ)) + (-1) ^ (n + 1).toNat / (2 * ((n : ℝ) + 1) + 1) := by have h := congrArg (fun x : ℚ => (x : ℝ)) s2_5; push_cast at h ⊢; linear_combination h
          exact congrArg (fun t : ℝ => Real.pi / 4 - t) e_w
      _ = (-1) ^ (n + 1).toNat * (∫ t in 0..1, (t ^ (2 * (n + 1)).toNat / (1 + t ^ 2) : ℝ)) - (-1) ^ (n + 1).toNat / (2 * ((n : ℝ) + 1) + 1) := by have hz1 : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := (by exact_mod_cast r778_2.ne'); linear_combination (norm := (field)) ((16) / (((4 : ℝ)) * ((4 : ℝ)))) * hIH
      _ = (-1) ^ (n + 1).toNat * -1 * (∫ t in 0..1, (t ^ (2 * (n + 1 + 1)).toNat / (1 + t ^ 2) : ℝ)) := by have hz1 : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := (by exact_mod_cast r778_2.ne'); linear_combination (norm := (field)) ((-1) ^ (n + 1).toNat) * s2_6
      _ = (-1) ^ (n + 1 + 1).toNat * (∫ t in 0..1, (t ^ (2 * (n + 1 + 1)).toNat / (1 + t ^ 2) : ℝ)) := by
          have e_w : ((-1) ^ (n + 1).toNat * -1 : ℝ) = (-1) ^ (n + 1 + 1).toNat := by have h := congrArg (fun x : ℤ => (x : ℝ)) s2_7.symm; push_cast at h ⊢; linear_combination h
          exact congrArg (fun u : ℝ => u * (∫ t in 0..1, (t ^ (2 * (n + 1 + 1)).toNat / (1 + t ^ 2) : ℝ))) e_w

end Parley.Proofs.Wiedijk.Leibniz.SeriesRemainder
