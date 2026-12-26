module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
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
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Hammack.ProductOfOneMinusHalves.PowerOfTwoAtLeastFour
public import Parley.Proofs.Hammack.ProductStepBound.ProductStepBound

/-! Written from proofs/hammack/product-of-one-minus-halves.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ProductOfOneMinusHalves.ProductOfOneMinusHalves

theorem product_of_one_minus_halves (n : ℤ) (hH1 : 0 < n) :
    (∏ k ∈ Finset.Icc (1 : ℤ) n, (1 - 1 / 2 ^ k.toNat : ℚ)) ≥ 1 / 4 + 1 / 2 ^ (n + 1).toNat := by
  -- 1. induction on m starting at 1
  have s1 : ∀ m : ℤ, 0 < m → (∏ k ∈ Finset.Icc (1 : ℤ) m, (1 - 1 / 2 ^ k.toNat : ℚ)) ≥ 1 / 4 + 1 / 2 ^ (m + 1).toNat := by
    intro m h_m
    replace h_m : 1 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. calculation
      calc (∏ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 - 1 / 2 ^ k.toNat : ℚ)) = 1 - 1 / 2 ^ 1 := by
            have hI : (∏ b ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 - 1 / 2 ^ b.toNat : ℚ)) = 1 - 1 / 2 ^ 1 := by exact ((Parley.Items.Stdlib.Sums.mun_product_single (t := (fun k : ℤ => (1 - 1 / 2 ^ k.toNat : ℚ))) (a := (1 : ℤ))))
            exact hI
        _ ≥ 1 / 4 + 1 / 2 ^ (1 + 1) := by norm_num
    | succ m hK1 hIH =>
      -- 1.2. lem:power-of-two-at-least-four
      have s1_2 : (2 ^ (m + 1).toNat : ℤ) ≥ 4 := by exact (Parley.Proofs.Hammack.ProductOfOneMinusHalves.PowerOfTwoAtLeastFour.power_of_two_at_least_four (m := m) (lt_of_lt_of_le zero_lt_one hK1))
      -- 1.3. mun:power-nat a := 2, m := m + 1
      have s1_3 : (0 : ℤ) < 2 ^ (m + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (2 : ℤ)) (by norm_num) (m := m + 1) (add_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one hK1)) (by norm_num)))
      -- 1.4. inequalities, from 1.3
      have s1_4 : (2 ^ (m + 1).toNat : ℤ) > 0 := by linarith only [s1_3]
      -- 1.5. mun:reciprocal-positive x := 2ᵐ⁺¹, from 1.4
      have s1_5 : (1 / 2 ^ (m + 1).toNat : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (2 ^ (m + 1).toNat : ℚ)) (by exact_mod_cast s1_4))
      -- 1.6. mun:reciprocal-order x := 4, y := 2ᵐ⁺¹, from 1.2, 1.4
      have s1_6 : (1 / 2 ^ (m + 1).toNat : ℚ) ≤ 1 / 4 := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (4 : ℚ)) (by norm_num) (y := (2 ^ (m + 1).toNat : ℚ)) (by exact_mod_cast s1_4))).mp (by exact_mod_cast ge_iff_le.mp s1_2)
      -- 1.7. mun:product-real a := 1, b := m
      -- 1.8. mun:exponent-step a := 2, m := m + 1
      have s1_8 : (2 ^ (m + 1 + 1).toNat : ℤ) = 2 ^ (m + 1).toNat * 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := m + 1) (add_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one hK1)) (by norm_num)))
      -- 1.9. algebra
      have s1_9 : (1 / 4 + 1 / 2 ^ (m + 1).toNat / 2 : ℚ) = 1 / 4 + 1 / (2 ^ (m + 1).toNat * 2) := by have hz1 : (2 ^ (m + 1).toNat : ℚ) ≠ 0 := (by positivity); field
      -- 1.10. calculation
      have r89_1 : m ≥ 1 := by linarith only [lt_of_lt_of_le zero_lt_one hK1]
      calc (∏ k ∈ Finset.Icc (1 : ℤ) (m + 1), (1 - 1 / 2 ^ k.toNat : ℚ)) = (∏ k ∈ Finset.Icc (1 : ℤ) m, (1 - 1 / 2 ^ k.toNat : ℚ)) * (1 - 1 / 2 ^ (m + 1).toNat) := by exact (Parley.Items.Stdlib.Sums.mun_product_extended_set (t := (fun k : ℤ => (1 - 1 / 2 ^ k.toNat : ℚ))) (a := (1 : ℤ)) (n := m) r89_1)
        _ ≥ 1 / 4 + 1 / 2 ^ (m + 1).toNat / 2 := by
            have hI : (∏ k ∈ Finset.Icc (1 : ℤ) m, (1 - 1 / 2 ^ k.toNat : ℚ)) * (1 - 1 / 2 ^ (m + 1).toNat) ≥ 1 / 4 + 1 / 2 ^ (m + 1).toNat / 2 := by (have hyp := ((Parley.Proofs.Hammack.ProductStepBound.ProductStepBound.product_step_bound (t := (1 / 2 ^ (m + 1).toNat : ℝ)) (p := ∏ k ∈ Finset.Icc (1 : ℤ) m, (1 - 1 / 2 ^ k.toNat : ℝ)) (show 0 < (1 / 2 ^ (m + 1).toNat : ℝ) by have hyp := (Rat.cast_lt (K := ℝ)).mpr (gt_iff_lt.mp s1_5); simp only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat] at hyp; exact hyp) (show (1 / 2 ^ (m + 1).toNat : ℝ) ≤ 1 / 4 by have hyp := (Rat.cast_le (K := ℝ)).mpr s1_6; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at hyp; exact hyp) (show (∏ k ∈ Finset.Icc (1 : ℤ) m, (1 - 1 / 2 ^ k.toNat : ℝ)) ≥ 1 / 4 + (1 / 2 ^ (m + 1).toNat : ℝ) by have hyp := (Rat.cast_le (K := ℝ)).mpr hIH; simp only [Rat.cast_prod, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp))); rify; exact_mod_cast hyp)
            exact hI
        _ = 1 / 4 + 1 / (2 ^ (m + 1).toNat * 2) := s1_9
        _ = 1 / 4 + 1 / 2 ^ (m + 1 + 1).toNat := by
            have e_w : (2 ^ (m + 1).toNat * 2 : ℚ) = 2 ^ (m + 1 + 1).toNat := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s1_8.symm; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun t : ℚ => 1 / 4 + 1 / t) e_w
  -- 2. instantiate m := n in line 1
  exact (s1 n hH1)

end Parley.Proofs.Hammack.ProductOfOneMinusHalves.ProductOfOneMinusHalves
