module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Hammack.WeightedBinomialSum.BinomialRowSum
public import Parley.Proofs.Hammack.WeightedBinomialSum.WeightedTerm

/-! Written from proofs/hammack/weighted-binomial-sum.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.WeightedBinomialSum.WeightedRowSum

lemma weighted_row_sum (m : ℤ) (hH1 : 0 ≤ m) :
    (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (k * (LeanBridges.Counting.choose (m + 1) k : ℤ) : ℤ)) = (m + 1) * 2 ^ m.toNat := by
  -- 1. lem:weighted-term
  have s1 : ∀ k : ℤ, k ∈ Finset.Icc 1 (m + 1) → k * (LeanBridges.Counting.choose (m + 1) k : ℤ) = (m + 1) * (LeanBridges.Counting.choose m (k - 1) : ℤ) := by intro k h_k; (exact (Parley.Proofs.Hammack.WeightedBinomialSum.WeightedTerm.weighted_term (m := m) hH1 (k := k) h_k))
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. proof
  -- what this block shows, Lean's types give
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. calculation
  have s6 : (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℤ) : ℤ)) = 2 ^ m.toNat := by
    calc (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m k : ℤ) : ℤ)) := by
          have hI : (∑ c ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose m c : ℤ) : ℤ)) = (∑ d ∈ Finset.Icc (0 + 1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (d - 1) : ℤ) : ℤ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_shift (t := (fun k : ℤ => (LeanBridges.Counting.choose m k : ℤ))) (a := (0 : ℤ)) (b := m) (c := (1 : ℤ))))
          simpa only [zero_add, Int.cast_zero, Int.cast_one] using hI.symm
      _ = 2 ^ m.toNat := by exact (Parley.Proofs.Hammack.WeightedBinomialSum.BinomialRowSum.binomial_row_sum (m := m) hH1)
  -- 7. calculation
  calc (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (k * (LeanBridges.Counting.choose (m + 1) k : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((m + 1) * (LeanBridges.Counting.choose m (k - 1) : ℤ) : ℤ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => k * (LeanBridges.Counting.choose (m + 1) k : ℤ))) (u := (fun k : ℤ => (m + 1) * (LeanBridges.Counting.choose m (k - 1) : ℤ))) (a := (1 : ℤ)) (b := m + 1) s1)
    _ = (m + 1) * (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (k - 1) : ℤ) : ℤ)) := by
        have hI : (m + 1) * (∑ c ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose m (c - 1) : ℤ) : ℤ)) = (∑ d ∈ Finset.Icc (1 : ℤ) (m + 1), ((m + 1) * (LeanBridges.Counting.choose m (d - 1) : ℤ) : ℤ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_scaled (t := (fun k : ℤ => (LeanBridges.Counting.choose m (k - 1) : ℤ))) (a := (1 : ℤ)) (b := m + 1) (c := m + 1)))
        exact hI.symm
    _ = (m + 1) * 2 ^ m.toNat := congrArg (fun t : ℤ => (m + 1) * t) s6

end Parley.Proofs.Hammack.WeightedBinomialSum.WeightedRowSum
