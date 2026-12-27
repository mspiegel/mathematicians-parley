module

public import Counting
public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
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
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Basel.BinomialComplexStep

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.BinomialComplex

lemma binomial_complex (x : ℂ) (y : ℂ) (n : ℤ) (hH3 : 0 ≤ n) :
    (x + y) ^ n.toNat = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((LeanBridges.Counting.choose n k : ℂ) * x ^ (n - k) * y ^ k.toNat : ℂ)) := by
  -- the theorem. induction on m starting at 0
  have hG : ∀ m : ℤ, 0 ≤ m → (x + y) ^ m.toNat = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat : ℂ)) := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. mun:binomial-zero-index n := 0
      have s1 : (LeanBridges.Counting.choose (0 : ℤ) (0 : ℤ) : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_binomial_zero_index (n := (0 : ℤ)) (by norm_num))
      -- 2. calculation
      have s2 : (x + y) ^ 0 = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((LeanBridges.Counting.choose (0 : ℤ) k : ℂ) * x ^ (0 - k) * y ^ k.toNat : ℂ)) := by
        calc (x + y) ^ 0 = 1 := by ring1
          _ = x ^ 0 * y ^ 0 := by ring1
          _ = (LeanBridges.Counting.choose (0 : ℤ) (0 : ℤ) : ℂ) * x ^ 0 * y ^ 0 := by
              have e_w : (LeanBridges.Counting.choose (0 : ℤ) (0 : ℤ) : ℂ) = 1 := by have hyp := congrArg (fun x : ℤ => (x : ℂ)) s1; push_cast at hyp ⊢; linear_combination hyp
              (have hyp := (congrArg (fun t : ℂ => t * x ^ 0 * y ^ 0) e_w).symm; push_cast [one_mul] at hyp ⊢; exact_mod_cast hyp)
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((LeanBridges.Counting.choose (0 : ℤ) k : ℂ) * x ^ (0 - k) * y ^ k.toNat : ℂ)) := by (have hyp := (Parley.Items.Stdlib.Sums.mun_sum_single_complex (t := (fun k : ℤ => (LeanBridges.Counting.choose (0 : ℤ) k : ℂ) * x ^ (0 - k) * y ^ k.toNat)) (a := (0 : ℤ))); simp only [Int.cast_zero, sub_zero, Int.reduceToNat] at hyp ⊢; exact_mod_cast hyp.symm)
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s2
    | succ m hK hIH =>
      -- 3. calculation
      calc (x + y) ^ (m + 1).toNat = (x + y) ^ m.toNat * (x + y) := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := x + y) (m := m) hK)
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℂ) * x ^ (m - k) * y ^ k.toNat : ℂ)) * (x + y) := congrArg (fun t : ℂ => t * (x + y)) hIH
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1) k : ℂ) * x ^ (m + 1 - k) * y ^ k.toNat : ℂ)) := by exact (Parley.Proofs.Wiedijk.Basel.BinomialComplexStep.binomial_complex_step (x := x) (y := y) (m := m) hK)
  -- the suffices line. instantiate m := n in G
  exact (hG n hH3)

end Parley.Proofs.Wiedijk.Basel.BinomialComplex
