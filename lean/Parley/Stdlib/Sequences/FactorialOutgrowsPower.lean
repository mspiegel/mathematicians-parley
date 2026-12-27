module

public import Counting
public import Functions
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.FactorialOutgrowsPower

theorem factorial_outgrows_power (y : ℝ) (hH2 : y ≥ 0) (K : ℤ) (hH3 : 0 < K) (hH4 : (K : ℝ) > y) :
    (∀ j : ℤ, 0 ≤ j → y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ) ≤ y ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ)) := by
  -- 1. induction on j starting at 0
  intro j h_j
  replace h_j : 0 ≤ j := by omega
  induction j, h_j using LeanBridges.Functions.le_induction with
  | base =>
    -- 1.1. algebra
    have s1_1 : K + 0 = K := by
      refine (show K + 0 = K ↔ K = K by simp only [add_zero]).mpr ?_
      ring1
    -- 1.2. inequalities
    have s1_2 : y ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ) ≤ y ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ) := by linarith
    -- 1.3. substitute K = K + 0 (line 1.1) into line 1.2
    exact Eq.subst (motive := (fun t : ℤ => y ^ t.toNat / (LeanBridges.Counting.factorial t : ℝ) ≤ y ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ))) s1_1.symm s1_2
  | succ j hK1 hIH =>
    -- 1.4. def:factorial n := K + j
    have s1_4 : (LeanBridges.Counting.factorial (K + j + 1) : ℤ) = (LeanBridges.Counting.factorial (K + j) : ℤ) * (K + j + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := K + j) (add_nonneg (le_of_lt hH3) (hK1)))
    -- 1.5. mun:exponent-step a := y, m := K + j
    have s1_5 : y ^ (K + j + 1).toNat = y ^ (K + j).toNat * y := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := y) (m := K + j) (add_nonneg (le_of_lt hH3) (hK1)))
    -- 1.6. mun:factorial-nat n := K + j
    have s1_6 : 0 < (LeanBridges.Counting.factorial (K + j) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := K + j) (add_nonneg (le_of_lt hH3) (hK1)))
    -- 1.7. inequalities, from 1.6
    have s1_7 : (LeanBridges.Counting.factorial (K + j) : ℤ) > 0 := by linarith only [s1_6]
    -- 1.8. mun:power-nonneg a := y, m := K + j, from H2
    have s1_8 : y ^ (K + j).toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := y) (m := K + j) (add_nonneg (le_of_lt hH3) (hK1)) hH2)
    -- 1.9. mun:quotient-nonneg x := y^(K + j), y := (K + j)!, from 1.7, 1.8
    have s1_9 : y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := y ^ (K + j).toNat) (y := (LeanBridges.Counting.factorial (K + j) : ℝ)) s1_8 (by exact_mod_cast s1_7))
    -- 1.10. inequalities, from H3, K1
    have s1_10 : K + j + 1 > 0 := by linarith only [hH3, hK1]
    -- 1.11. inequalities
    have s1_11 : K + j + 1 ≠ 0 := ne_of_gt (by linarith only [s1_10])
    -- 1.12. inequalities, from K1
    have s1_12 : 0 < j + 1 := by linarith only [hK1]
    -- 1.13. inequalities
    have s1_13 : K < K + j + 1 := by linarith only [s1_12]
    -- 1.14. transitivity, from H4, 1.13
    have s1_14 : y < (K : ℝ) + (j : ℝ) + 1 := by exact lt_trans hH4 (show (K : ℝ) < (K : ℝ) + (j : ℝ) + 1 by exact_mod_cast s1_13)
    -- 1.15. inequalities
    have s1_15 : y ≤ (K : ℝ) + (j : ℝ) + 1 := by linarith only [s1_14]
    -- 1.16. calculation
    have r1814_1 : K + j + 1 ≠ 0 := by exact s1_11
    have s1_16 : y / ((K : ℝ) + (j : ℝ) + 1) ≤ 1 := by
      calc y / ((K : ℝ) + (j : ℝ) + 1) ≤ ((K : ℝ) + (j : ℝ) + 1) / ((K : ℝ) + (j : ℝ) + 1) := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := y) (y := (K : ℝ) + (j : ℝ) + 1) (c := (K : ℝ) + (j : ℝ) + 1) s1_15 (by exact_mod_cast s1_10))
        _ = 1 := by have hz1 : (K : ℝ) + (j : ℝ) + 1 ≠ 0 := (by exact_mod_cast r1814_1); field
    -- 1.17. mun:multiply-le-nonneg x := y/(K + j + 1), y := 1, c := y^(K + j)/(K + j)!, from 1.9, 1.16
    have r1820_1 : K + j + 1 ≠ 0 := by exact s1_11
    have s1_17 : y / ((K : ℝ) + (j : ℝ) + 1) * (y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ)) ≤ 1 * (y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ)) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := y / ((K : ℝ) + (j : ℝ) + 1)) (y := (1 : ℝ)) (c := y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ)) s1_16 s1_9)
    -- 1.18. calculation
    have r1824_1 : K + j + 1 ≠ 0 := by exact s1_11
    have s1_18 : y ^ (K + j + 1).toNat / (LeanBridges.Counting.factorial (K + j + 1) : ℝ) = y / ((K : ℝ) + (j : ℝ) + 1) * (y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ)) := by
      calc y ^ (K + j + 1).toNat / (LeanBridges.Counting.factorial (K + j + 1) : ℝ) = y ^ (K + j).toNat * y / (LeanBridges.Counting.factorial (K + j + 1) : ℝ) := congrArg (fun t : ℝ => t / (LeanBridges.Counting.factorial (K + j + 1) : ℝ)) s1_5
        _ = y ^ (K + j).toNat * y / ((LeanBridges.Counting.factorial (K + j) : ℝ) * ((K : ℝ) + (j : ℝ) + 1)) := by
            have e_w : (LeanBridges.Counting.factorial (K + j + 1) : ℝ) = (LeanBridges.Counting.factorial (K + j) : ℝ) * ((K : ℝ) + (j : ℝ) + 1) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s1_4; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun t : ℝ => y ^ (K + j).toNat * y / t) e_w
        _ = y / ((K : ℝ) + (j : ℝ) + 1) * (y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ)) := by have hz1 : (LeanBridges.Counting.factorial (K + j) : ℝ) ≠ 0 := (by positivity); have hz2 : (K : ℝ) + (j : ℝ) + 1 ≠ 0 := (by exact_mod_cast r1824_1); field
    -- 1.19. algebra
    have s1_19 : K + (j + 1) = K + j + 1 := by ring1
    -- 1.20. calculation
    calc y ^ (K + (j + 1)).toNat / (LeanBridges.Counting.factorial (K + (j + 1)) : ℝ) = y ^ (K + j + 1).toNat / (LeanBridges.Counting.factorial (K + j + 1) : ℝ) := congrArg (fun t : ℤ => y ^ t.toNat / (LeanBridges.Counting.factorial t : ℝ)) s1_19
      _ = y / ((K : ℝ) + (j : ℝ) + 1) * (y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ)) := s1_18
      _ ≤ 1 * (y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ)) := s1_17
      _ = y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ) := by
          refine (show 1 * (y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ)) = y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ) ↔ y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ) = y ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ) by simp only [one_mul]).mpr ?_
          have hz1 : (LeanBridges.Counting.factorial (K + j) : ℝ) ≠ 0 := (by positivity); field
      _ ≤ y ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ) := hIH

end Parley.Stdlib.Sequences.FactorialOutgrowsPower
