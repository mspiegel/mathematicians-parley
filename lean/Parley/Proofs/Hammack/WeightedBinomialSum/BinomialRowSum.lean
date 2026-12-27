module

public import Counting
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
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
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Binomial.Binomial

/-! Written from proofs/hammack/weighted-binomial-sum.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.WeightedBinomialSum.BinomialRowSum

lemma binomial_row_sum (m : ℤ) (hH1 : 0 ≤ m) :
    (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℤ) : ℤ)) = 2 ^ m.toNat := by
  -- 1. proof
  have s1 : ∀ k : ℤ, k ∈ Finset.Icc 0 m → (LeanBridges.Counting.choose m k : ℚ) * 1 ^ (m - k) * 1 ^ k.toNat = (LeanBridges.Counting.choose m k : ℚ) := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 1.1. mun:one-power m := m − k
    have s1_1 : (1 ^ (m - k) : ℚ) = 1 := by exact (Parley.Items.Stdlib.Numbers.mun_one_power (m := m - k))
    -- 1.2. mun:one-power m := k
    have s1_2 : (1 ^ k.toNat : ℤ) = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_one_power (m := k)); simp only [parley_zpow_toNat (n := k) (h := le_trans (by norm_num) (Finset.mem_Icc.mp hJ).1)] at hyp ⊢; exact_mod_cast hyp)
    -- 1.3. calculation
    calc (LeanBridges.Counting.choose m k : ℚ) * 1 ^ (m - k) * 1 ^ k.toNat = (LeanBridges.Counting.choose m k : ℚ) * 1 ^ k.toNat := by (have hyp := congrArg (fun t : ℚ => (LeanBridges.Counting.choose m k : ℚ) * t * 1 ^ k.toNat) s1_1; push_cast [mul_one] at hyp ⊢; exact_mod_cast hyp)
      _ = (LeanBridges.Counting.choose m k : ℚ) := by
          have e_w : (1 ^ k.toNat : ℚ) = 1 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s1_2; push_cast at hyp ⊢; linear_combination hyp
          (have hyp := congrArg (fun t : ℚ => (LeanBridges.Counting.choose m k : ℚ) * t) e_w; push_cast [mul_one] at hyp ⊢; exact_mod_cast hyp)
  -- 2. arithmetic
  have s2 : (1 + 1 : ℤ) = 2 := by norm_num
  -- 3. calculation
  qify
  calc (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℚ) : ℚ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℚ) * 1 ^ (m - k) * 1 ^ k.toNat : ℚ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (LeanBridges.Counting.choose m k : ℚ))) (u := (fun k : ℤ => (LeanBridges.Counting.choose m k : ℚ) * 1 ^ (m - k) * 1 ^ k.toNat)) (a := (0 : ℤ)) (b := m) (fun k h_k => (s1 k h_k).symm))
    _ = (1 + 1) ^ m.toNat := by
        have hI : (1 + 1) ^ m.toNat = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℚ) * 1 ^ (m - k) * 1 ^ k.toNat : ℚ)) := by (have hyp := ((Parley.Proofs.Wiedijk.Binomial.Binomial.binomial (x := (1 : ℝ)) (y := (1 : ℝ)) (n := m) hH1)); rify; exact_mod_cast hyp)
        exact hI.symm
    _ = 2 ^ m.toNat := by
        have e_w : (1 + 1 : ℚ) = 2 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2; push_cast at hyp ⊢; linear_combination hyp
        exact congrArg (fun t : ℚ => t ^ m.toNat) e_w

end Parley.Proofs.Hammack.WeightedBinomialSum.BinomialRowSum
