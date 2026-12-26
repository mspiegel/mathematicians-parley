module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.SumAtTheCentre

theorem sum_at_the_centre (a : ℤ → ℝ) :
    (∀ n : ℤ, 0 ≤ n → (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * 0 ^ k.toNat : ℝ)) = a 0) := by
  -- 1. induction on n starting at 0
  intro n h_n
  replace h_n : 0 ≤ n := by omega
  induction n, h_n using LeanBridges.Functions.le_induction with
  | base =>
    -- 1.1. calculation
    calc (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a k * 0 ^ k.toNat : ℝ)) = a 0 * 0 ^ 0 := by
          have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a b * 0 ^ b.toNat : ℝ)) = a 0 * 0 ^ 0 := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => a k * 0 ^ k.toNat)) (a := (0 : ℤ))))
          exact hI
      _ = a 0 := by ring1
  | succ n hK1 hIH =>
    -- 1.2. mun:nat0-successor k := n
    have s1_2 : 0 < n + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := n) hK1)
    -- 1.3. mun:zero-power n := n + 1, from 1.2
    have s1_3 : (0 ^ (n + 1).toNat : ℤ) = 0 := by exact (Parley.Items.Stdlib.Numbers.mun_zero_power (n := n + 1) s1_2)
    -- 1.4. calculation
    calc (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (a k * 0 ^ k.toNat : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * 0 ^ k.toNat : ℝ)) + a (n + 1) * 0 ^ (n + 1).toNat := by exact (Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => a k * 0 ^ k.toNat)) (n := n) hK1)
      _ = a 0 + a (n + 1) * 0 ^ (n + 1).toNat := congrArg (fun t : ℝ => t + a (n + 1) * 0 ^ (n + 1).toNat) hIH
      _ = a 0 + a (n + 1) * 0 := by
          have e_w : (0 ^ (n + 1).toNat : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s1_3; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℝ => a 0 + a (n + 1) * t) e_w
      _ = a 0 := by ring1

end Parley.Proofs.Wiedijk.Taylor.SumAtTheCentre
