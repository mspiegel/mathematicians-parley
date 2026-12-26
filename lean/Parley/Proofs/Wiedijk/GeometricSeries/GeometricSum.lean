module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/geometric-series.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.GeometricSeries.GeometricSum

theorem geometric_sum (a : ℝ) (hH2 : a ≠ 1) (n : ℤ) (hH3 : 0 ≤ n) :
    (∑ j ∈ Finset.Icc (0 : ℤ) n, (a ^ j.toNat : ℝ)) = (1 - a ^ (n + 1).toNat) / (1 - a) := by
  -- the theorem. induction on k starting at 0
  have r18_1 : 1 - a ≠ 0 := by intro hyp; exact hH2 (by linear_combination (-1) * hyp)
  have hG : ∀ k : ℤ, 0 ≤ k → (∑ j ∈ Finset.Icc (0 : ℤ) k, (a ^ j.toNat : ℝ)) = (1 - a ^ (k + 1).toNat) / (1 - a) := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. calculation
      have s1 : (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a ^ j.toNat : ℝ)) = 1 := by
        calc (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a ^ j.toNat : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a ^ j.toNat : ℝ)) := rfl
          _ = a ^ 0 := by
              have hI : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a ^ k.toNat : ℝ)) = a ^ 0 := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun j : ℤ => a ^ j.toNat)) (a := (0 : ℤ))))
              exact hI
          _ = 1 := by ring1
      -- 2. calculation
      have r28_1 : 1 - a ≠ 0 := by intro hyp; exact hH2 (by linear_combination (-1) * hyp)
      have s2 : (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a ^ j.toNat : ℝ)) = (1 - a) / (1 - a) := by
        calc (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a ^ j.toNat : ℝ)) = 1 := s1
          _ = (1 - a) / (1 - a) := by have hz1 : 1 - a ≠ 0 := r28_1; field
      simpa only [zero_add, pow_one, Int.reduceAdd, Int.reduceToNat, Nat.reduceAdd, Int.cast_zero] using s2
    | succ k hK hIH =>
      -- 3. calculation
      have s3 : (∑ j ∈ Finset.Icc (0 : ℤ) (k + 1), (a ^ j.toNat : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) k, (a ^ j.toNat : ℝ)) + a ^ (k + 1).toNat := by
        calc (∑ j ∈ Finset.Icc (0 : ℤ) (k + 1), (a ^ j.toNat : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) (k + 1), (a ^ j.toNat : ℝ)) := rfl
          _ = (∑ j ∈ Finset.Icc (0 : ℤ) k, (a ^ j.toNat : ℝ)) + a ^ (k + 1).toNat := by exact (Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun j : ℤ => a ^ j.toNat)) (n := k) hK)
          _ = (∑ j ∈ Finset.Icc (0 : ℤ) k, (a ^ j.toNat : ℝ)) + a ^ (k + 1).toNat := rfl
      -- 4. mun:exponent-step m := k + 1
      have s4 : a ^ (k + 1 + 1).toNat = a ^ (k + 1).toNat * a := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := a) (m := k + 1) (add_nonneg (hK) (by norm_num)))
      -- 5. calculation
      have r47_1 : 1 - a ≠ 0 := by intro hyp; exact hH2 (by linear_combination (-1) * hyp)
      calc (∑ j ∈ Finset.Icc (0 : ℤ) (k + 1), (a ^ j.toNat : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) k, (a ^ j.toNat : ℝ)) + a ^ (k + 1).toNat := s3
        _ = (1 - a ^ (k + 1).toNat) / (1 - a) + a ^ (k + 1).toNat := congrArg (fun t : ℝ => t + a ^ (k + 1).toNat) hIH
        _ = (1 - a ^ (k + 1).toNat * a) / (1 - a) := by have hz1 : 1 - a ≠ 0 := r47_1; field
        _ = (1 - a ^ (k + 1 + 1).toNat) / (1 - a) := congrArg (fun t : ℝ => (1 - t) / (1 - a)) s4.symm
  -- the suffices line. instantiate k := n in G
  have r15_1 : 1 - a ≠ 0 := by intro hyp; exact hH2 (by linear_combination (-1) * hyp)
  exact (hG n hH3)

end Parley.Proofs.Wiedijk.GeometricSeries.GeometricSum
