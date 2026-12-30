module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/relations-written-the-other-way.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnInductionEndingTurned

theorem an_induction_ending_turned (n : ℤ) (hH1 : 0 < n) :
    (∑ k ∈ Finset.Icc (0 : ℤ) n, (2 ^ k.toNat : ℤ)) = 2 ^ (n + 1).toNat - 1 := by
  set! S : ℤ → ℤ := fun m : ℤ => ∑ j ∈ Finset.Icc (0 : ℤ) m, (2 ^ j.toNat : ℤ) with hD1
  -- 1. induction on k starting at 0
  have s1 : ∀ k : ℤ, 0 ≤ k → S k = 2 ^ (k + 1).toNat - 1 := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. calculation
      have s1_1 : 2 ^ 1 - 1 = S 0 := by
        symm
        calc S 0 = (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (2 ^ j.toNat : ℤ)) := by simp (disch := omega) only [hD1]
          _ = 2 ^ 0 := by
              have hI : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (2 ^ k.toNat : ℤ)) = 2 ^ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun j : ℤ => (2 ^ j.toNat : ℚ))) (a := (0 : ℤ))))
              exact hI
          _ = 2 ^ 1 - 1 := by norm_num
      exact by (have hyp := s1_1.symm; simp only [zero_add, Int.reduceAdd, Int.reduceToNat, Nat.reduceAdd] at hyp ⊢; exact_mod_cast hyp)
    | succ k hK hIH =>
      -- 1.2. calculation
      have r108_1 : k ≥ 0 := by exact hK
      have s1_2 : S k + 2 ^ (k + 1).toNat = S (k + 1) := by
        symm
        calc S (k + 1) = (∑ j ∈ Finset.Icc (0 : ℤ) (k + 1), (2 ^ j.toNat : ℤ)) := by simp (disch := omega) only [hD1]
          _ = (∑ j ∈ Finset.Icc (0 : ℤ) k, (2 ^ j.toNat : ℤ)) + 2 ^ (k + 1).toNat := by
              have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (k + 1), (2 ^ b.toNat : ℤ)) = (∑ b ∈ Finset.Icc (0 : ℤ) k, (2 ^ b.toNat : ℤ)) + 2 ^ (k + 1).toNat := by exact_mod_cast ((Parley.Items.Stdlib.Sums.mun_sum_extended (t := (fun j : ℤ => (2 ^ j.toNat : ℚ))) (a := (0 : ℤ)) (n := k) r108_1))
              exact hI
          _ = S k + 2 ^ (k + 1).toNat := by simp (disch := omega) only [hD1]
      -- 1.3. mun:exponent-step a := 2, m := k + 1
      have s1_3 : (2 ^ (k + 1).toNat * 2 : ℤ) = 2 ^ (k + 1 + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := k + 1) (add_nonneg (hK) (by norm_num))).symm
      -- 1.4. calculation
      have s1_4 : 2 ^ (k + 1 + 1).toNat - 1 = S (k + 1) := by
        symm
        calc S (k + 1) = S k + 2 ^ (k + 1).toNat := s1_2.symm
          _ = 2 ^ (k + 1).toNat - 1 + 2 ^ (k + 1).toNat := congrArg (fun t : ℤ => t + 2 ^ (k + 1).toNat) hIH
          _ = 2 ^ (k + 1).toNat * 2 - 1 := by ring1
          _ = 2 ^ (k + 1 + 1).toNat - 1 := congrArg (fun t : ℤ => t - 1) s1_3
      exact s1_4.symm
  -- 2. calculation
  calc (∑ k ∈ Finset.Icc (0 : ℤ) n, (2 ^ k.toNat : ℤ)) = S n := by simp (disch := omega) only [hD1]
    _ = 2 ^ (n + 1).toNat - 1 := by exact (s1 n (le_of_lt hH1))

end Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnInductionEndingTurned
