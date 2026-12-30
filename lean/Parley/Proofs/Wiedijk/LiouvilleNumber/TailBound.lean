module

public import Counting
public import Functions
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.LiouvilleNumber.FactorialGap
public import Parley.Proofs.Wiedijk.LiouvilleNumber.PartialSumReal

/-! Written from proofs/wiedijk/liouville-number.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.LiouvilleNumber.TailBound

lemma tail_bound (n : ℤ) (hH1 : 0 < n) :
    (∀ j : ℤ, 0 ≤ j → (∑ k ∈ Finset.Icc (1 : ℤ) (n + j), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ 2 / 2 ^ LeanBridges.Counting.factorial (n + 1) - 2 / 2 ^ ((LeanBridges.Counting.factorial (n + 1) : ℤ) + j).toNat) := by
  have hD1_kind : 0 < (LeanBridges.Counting.factorial (n + 1) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := n + 1) (add_nonneg (le_of_lt hH1) (by norm_num)))
  set! A : ℤ := (LeanBridges.Counting.factorial (n + 1) : ℤ) with hD1
  have hD1_pos := hD1_kind
  -- 1. lem:factorial-gap
  have s1 : ∀ j : ℤ, 0 ≤ j → (LeanBridges.Counting.factorial (n + 1) : ℤ) + j ≤ (LeanBridges.Counting.factorial (n + 1 + j) : ℤ) := by exact (Parley.Proofs.Wiedijk.LiouvilleNumber.FactorialGap.factorial_gap (n := n) hH1)
  -- 2. lem:partial-sum-real m := n
  -- 3. induction on j starting at 0
  have s3 : ∀ j : ℤ, 0 ≤ j → (∑ k ∈ Finset.Icc (1 : ℤ) (n + j), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ 2 / 2 ^ A.toNat - 2 / 2 ^ (A + j).toNat := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      -- 3.1. algebra, from 2
      have s3_1 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = 2 / 2 ^ A.toNat - 2 / 2 ^ A.toNat := by have hz1 : (2 ^ A.toNat : ℚ) ≠ 0 := (by positivity); field
      -- 3.2. inequalities
      have s3_2 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ 2 / 2 ^ A.toNat - 2 / 2 ^ A.toNat := by linarith only [s3_1]
      simpa only [add_zero, Int.cast_one] using s3_2
    | succ j hK hIH =>
      -- 3.3. mun:nat-plus-nat0 a := n, b := j
      have s3_3 : 0 < n + j := by exact (Parley.Items.Stdlib.Numbers.mun_nat_plus_nat0 (a := n) hH1 (b := j) hK)
      -- 3.4. mun:power-positive a := 2, m := (n + j + 1)!
      have s3_4 : (2 ^ LeanBridges.Counting.factorial (n + j + 1) : ℤ) > 0 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_power_positive (a := (2 : ℚ)) (m := (LeanBridges.Counting.factorial (n + j + 1) : ℤ)) (by norm_num)); simp only [parley_zpow_toNat (n := (LeanBridges.Counting.factorial (n + j + 1) : ℤ)) (h := Nat.cast_nonneg _), zpow_natCast] at hyp ⊢; exact_mod_cast hyp)
      -- 3.5. algebra
      have s3_5 : n + j + 1 = n + (j + 1) := by ring1
      -- 3.6. substitute n + j + 1 = n + (j + 1) (line 3.5)
      have s3_6 : (∑ k ∈ Finset.Icc (1 : ℤ) (n + (j + 1)), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (n + j + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) := congrArg (fun t : ℤ => ∑ k ∈ Finset.Icc (1 : ℤ) t, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) s3_5.symm
      -- 3.7. mun:sum-extended a := 1, n := n + j
      have r148_1 : n + j ≥ 1 := by linarith only [s3_3]
      have s3_7 : (∑ k ∈ Finset.Icc (1 : ℤ) (n + j + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (n + j), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 1 / 2 ^ LeanBridges.Counting.factorial (n + j + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended (t := (fun k : ℤ => (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ))) (a := (1 : ℤ)) (n := n + j) r148_1)
      -- 3.8. algebra, from D0, 3.7
      have s3_8 : (∑ k ∈ Finset.Icc (1 : ℤ) (n + j + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (n + j), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 1 / 2 ^ LeanBridges.Counting.factorial (n + j + 1) := by have hz1 : (2 ^ LeanBridges.Counting.factorial (n + j + 1) : ℚ) ≠ 0 := (by positivity); linear_combination (norm := (field)) s3_7
      -- 3.9. instantiate j := j in line 1, from D1
      have s3_9 : A + j ≤ (LeanBridges.Counting.factorial (n + 1 + j) : ℤ) := by exact (s1 j hK)
      -- 3.10. substitute
      have s3_10 : A + j ≤ (LeanBridges.Counting.factorial (n + j + 1) : ℤ) := by
        have c1 : n + 1 + j = n + j + 1 := by ring1
        have row1 : A + j ≤ (LeanBridges.Counting.factorial (n + j + 1) : ℤ) := Eq.subst (motive := (fun t : ℤ => A + j ≤ (LeanBridges.Counting.factorial t : ℤ))) c1 s3_9
        exact row1
      -- 3.11. mun:power-exponent-le a := 2, m := A + j, n := (n + j + 1)!, from 3.10
      have s3_11 : (2 ^ (A + j).toNat : ℤ) ≤ 2 ^ LeanBridges.Counting.factorial (n + j + 1) := by exact (Parley.Items.Stdlib.Numbers.mun_power_exponent_le (a := (2 : ℤ)) (m := A + j) (add_nonneg (le_of_lt hD1_pos) (hK)) (n := (LeanBridges.Counting.factorial (n + j + 1) : ℤ)) (Nat.cast_nonneg _) (by norm_num) s3_10)
      -- 3.12. mun:power-positive a := 2, m := A + j
      have s3_12 : (2 ^ (A + j).toNat : ℤ) > 0 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_power_positive (a := (2 : ℚ)) (m := A + j) (by norm_num)); simp only [parley_zpow_toNat (n := A + j) (h := add_nonneg (le_of_lt hD1_pos) (hK))] at hyp ⊢; exact_mod_cast hyp)
      -- 3.13. mun:reciprocal-order x := 2ᴬ⁺ʲ, y := 2^((n + j + 1)!), from 3.4, 3.11, 3.12
      have s3_13 : (1 / 2 ^ LeanBridges.Counting.factorial (n + j + 1) : ℚ) ≤ 1 / 2 ^ (A + j).toNat := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (2 ^ (A + j).toNat : ℚ)) (by exact_mod_cast s3_12) (y := (2 ^ LeanBridges.Counting.factorial (n + j + 1) : ℚ)) (by exact_mod_cast s3_4))).mp (by exact_mod_cast s3_11)
      -- 3.14. algebra
      have s3_14 : A + j + 1 = A + (j + 1) := by ring1
      -- 3.15. calculation
      have s3_15 : (2 ^ (A + j).toNat * 2 : ℤ) = 2 ^ (A + (j + 1)).toNat := by
        calc (2 ^ (A + j).toNat * 2 : ℤ) = 2 ^ (A + j + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := A + j) (add_nonneg (le_of_lt hD1_pos) (hK))).symm
          _ = 2 ^ (A + (j + 1)).toNat := by (have hyp := congrArg (fun t : ℤ => ((2 ^ t.toNat) : ℤ)) s3_14; push_cast at hyp ⊢; exact_mod_cast hyp)
      -- 3.16. algebra
      have s3_16 : (2 / (2 ^ (A + j).toNat * 2) : ℚ) = 1 / 2 ^ (A + j).toNat := by have hz1 : (2 ^ (A + j).toNat : ℚ) ≠ 0 := (by positivity); field
      -- 3.17. substitute 2ᴬ⁺ʲ·2 = 2ᴬ⁺⁽ʲ⁺¹⁾ (line 3.15) into line 3.16
      have s3_17 : (2 / 2 ^ (A + (j + 1)).toNat : ℚ) = 1 / 2 ^ (A + j).toNat := by
        have e_w : (2 ^ (A + j).toNat * 2 : ℚ) = 2 ^ (A + (j + 1)).toNat := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s3_15; push_cast at hyp ⊢; linear_combination hyp
        (have hyp := Eq.subst (motive := (fun t : ℚ => 2 / t = 1 / 2 ^ (A + j).toNat)) e_w s3_16; push_cast at hyp ⊢; exact_mod_cast hyp)
      -- 3.18. inequalities, from IH, 3.13
      have s3_18 : (∑ k ∈ Finset.Icc (1 : ℤ) (n + j), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 1 / 2 ^ LeanBridges.Counting.factorial (n + j + 1) ≤ 2 / 2 ^ A.toNat - 2 / 2 ^ (A + j).toNat + 1 / 2 ^ (A + j).toNat := by linarith only [hIH, s3_13, div_eq_mul_one_div (2 : ℚ) (2 ^ (A + j).toNat)]
      -- 3.19. calculation
      calc (∑ k ∈ Finset.Icc (1 : ℤ) (n + (j + 1)), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (n + j), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 1 / 2 ^ LeanBridges.Counting.factorial (n + j + 1) := by have hz1 : (2 ^ LeanBridges.Counting.factorial (n + j + 1) : ℚ) ≠ 0 := (by positivity); linear_combination (norm := (rw [show (∑ k ∈ Finset.Icc (1 : ℤ) (n + j + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (n + (j + 1)), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) by ring_nf]; field)) s3_8
        _ ≤ 2 / 2 ^ A.toNat - 2 / 2 ^ (A + j).toNat + 1 / 2 ^ (A + j).toNat := s3_18
        _ = 2 / 2 ^ A.toNat - 2 / 2 ^ (A + (j + 1)).toNat := by have hz1 : (2 ^ A.toNat : ℚ) ≠ 0 := (by positivity); have hz2 : (2 ^ (A + j).toNat : ℚ) ≠ 0 := (by positivity); have hz3 : (2 ^ (A + (j + 1)).toNat : ℚ) ≠ 0 := (by positivity); linear_combination (norm := (field)) s3_17
  -- 4. substitute A = (n + 1)! (D1) into line 3
  (have hyp := Eq.subst (motive := (fun t : ℤ => ∀ j : ℤ, 0 ≤ j → (∑ k ∈ Finset.Icc (1 : ℤ) (n + j), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) - (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ 2 / 2 ^ t.toNat - 2 / 2 ^ (t + j).toNat)) hD1 s3; push_cast [Int.toNat_natCast] at hyp ⊢; exact_mod_cast hyp)

end Parley.Proofs.Wiedijk.LiouvilleNumber.TailBound
