module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/hammack/inverse-squares-bounded.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.InverseSquaresBounded.InverseSquaresBounded

theorem inverse_squares_bounded (n : ℤ) (hH1 : 0 < n) :
    (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / (k : ℚ) ^ 2 : ℚ)) ≤ 2 - 1 / (n : ℚ) := by
  -- 1. induction on k starting at 1
  have s1 : ∀ k : ℤ, 0 < k → (∑ j ∈ Finset.Icc (1 : ℤ) k, (1 / (j : ℚ) ^ 2 : ℚ)) ≤ 2 - 1 / (k : ℚ) := by
    intro k h_k
    replace h_k : 1 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. calculation
      have s1_1 : (∑ j ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / (j : ℚ) ^ 2 : ℚ)) ≤ 2 - 1 / 1 := by
        calc (∑ j ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / (j : ℚ) ^ 2 : ℚ)) = 1 / 1 ^ 2 := by
              have hI : (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / (k : ℚ) ^ 2 : ℚ)) = 1 / 1 ^ 2 := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun j : ℤ => 1 / (j : ℚ) ^ 2)) (a := (1 : ℤ)))); push_cast at hyp ⊢; exact hyp)
              exact hI
          _ ≤ 2 - 1 / 1 := by norm_num
      (have hyp := s1_1; push_cast at hyp ⊢; exact hyp)
    | succ k hK hIH =>
      -- 1.2. mun:sum-extended a := 1, n := k
      have r28_1 : k ≥ 1 := by exact lt_of_lt_of_le zero_lt_one hK
      have s1_2 : (∑ j ∈ Finset.Icc (1 : ℤ) (k + 1), (1 / (j : ℚ) ^ 2 : ℚ)) = (∑ j ∈ Finset.Icc (1 : ℤ) k, (1 / (j : ℚ) ^ 2 : ℚ)) + 1 / ((k : ℚ) + 1) ^ 2 := by
        have hI : (∑ b ∈ Finset.Icc (1 : ℤ) (k + 1), (1 / (b : ℚ) ^ 2 : ℚ)) = (∑ b ∈ Finset.Icc (1 : ℤ) k, (1 / (b : ℚ) ^ 2 : ℚ)) + 1 / ((k : ℚ) + 1) ^ 2 := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_sum_extended (t := (fun j : ℤ => 1 / (j : ℚ) ^ 2)) (a := (1 : ℤ)) (n := k) r28_1)); push_cast at hyp ⊢; exact hyp)
        exact hI
      -- 1.3. inequalities, from K
      have s1_3 : k + 1 > 0 := by linarith only [lt_of_lt_of_le zero_lt_one hK]
      -- 1.4. algebra
      have s1_4 : 1 / (k : ℚ) - 1 / ((k : ℚ) + 1) = 1 / ((k : ℚ) * ((k : ℚ) + 1)) := by have hz1 : (k : ℚ) ≠ 0 := (by positivity); have hz2 : (k : ℚ) + 1 ≠ 0 := (by positivity); field
      -- 1.5. mun:square-positive x := k + 1
      have r38_1 : k + 1 ≠ 0 := ne_of_gt (by linarith only [s1_3])
      have s1_5 : (k + 1) ^ 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_positive (x := k + 1) r38_1)
      -- 1.6. mun:product-nonneg x := k, y := k + 1
      have r42_1 : k ≥ 0 := by linarith only [lt_of_lt_of_le zero_lt_one hK]
      have r42_2 : k + 1 ≥ 0 := by linarith only [s1_3]
      have s1_6 : k * (k + 1) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := k) (y := k + 1) r42_1 r42_2)
      -- 1.7. mun:product-nonzero x := k, y := k + 1
      have r47_1 : k ≠ 0 := by exact (lt_of_lt_of_le zero_lt_one hK).ne'
      have r47_2 : k + 1 ≠ 0 := ne_of_gt (by linarith only [s1_3])
      have s1_7 : k * (k + 1) ≠ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonzero (x := k) (y := k + 1) r47_1 r47_2)
      -- 1.8. inequalities, from 1.6, 1.7
      have s1_8 : k * (k + 1) > 0 := Or.elim (Ne.lt_or_gt s1_7) (fun h1 => by linarith only [s1_6, h1]) (fun h1 => by linarith only [s1_6, h1])
      -- 1.9. algebra
      have s1_9 : (k + 1) ^ 2 = k * (k + 1) + (k + 1) := by ring1
      -- 1.10. inequalities
      have s1_10 : k * (k + 1) < k * (k + 1) + (k + 1) := by linarith only [s1_3]
      -- 1.11. transitivity, from 1.10, 1.9
      have s1_11 : k * (k + 1) < (k + 1) ^ 2 := by exact LT.lt.trans_eq s1_10 s1_9.symm
      -- 1.12. inequalities
      have s1_12 : k * (k + 1) ≤ (k + 1) ^ 2 := by linarith only [s1_11]
      -- 1.13. mun:reciprocal-order x := k·(k + 1), y := (k + 1)², from 1.5, 1.8, 1.12
      have s1_13 : 1 / ((k : ℚ) + 1) ^ 2 ≤ 1 / ((k : ℚ) * ((k : ℚ) + 1)) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (k : ℚ) * ((k : ℚ) + 1)) (by exact_mod_cast s1_8) (y := ((k : ℚ) + 1) ^ 2) (by exact_mod_cast s1_5))).mp (by exact_mod_cast s1_12)
      -- 1.14. transitivity, from 1.13, 1.4
      have s1_14 : 1 / ((k : ℚ) + 1) ^ 2 ≤ 1 / (k : ℚ) - 1 / ((k : ℚ) + 1) := by exact LE.le.trans_eq s1_13 s1_4.symm
      -- 1.15. inequalities
      have s1_15 : (∑ j ∈ Finset.Icc (1 : ℤ) k, (1 / (j : ℚ) ^ 2 : ℚ)) + 1 / ((k : ℚ) + 1) ^ 2 ≤ 2 - 1 / (k : ℚ) + 1 / ((k : ℚ) + 1) ^ 2 := by linarith only [hIH]
      -- 1.16. inequalities
      have s1_16 : 2 - 1 / (k : ℚ) + 1 / ((k : ℚ) + 1) ^ 2 ≤ 2 - 1 / ((k : ℚ) + 1) := by linarith only [s1_14]
      -- 1.17. transitivity, from 1.2, 1.15, 1.16
      have s1_17 : (∑ j ∈ Finset.Icc (1 : ℤ) (k + 1), (1 / (j : ℚ) ^ 2 : ℚ)) ≤ 2 - 1 / ((k : ℚ) + 1) := by exact le_trans (Eq.trans_le s1_2 s1_15) s1_16
      (have hyp := s1_17; push_cast at hyp ⊢; exact hyp)
  -- 2. instantiate k := n in line 1
  exact (s1 n hH1)

end Parley.Proofs.Hammack.InverseSquaresBounded.InverseSquaresBounded
