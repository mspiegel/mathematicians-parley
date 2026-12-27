module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Proofs.Annals.TouchingCircles
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.TouchingCircles.PairSumPositive

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.SidesSum

theorem sides_sum (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) :
    a + b > 0 := by
  -- 1. D1, from H5
  have s1a : (8 : ℤ) ∣ a - 5 := hH5.1.1.1.1.1.1
  have s1b : (8 : ℤ) ∣ b - 5 := hH5.1.1.1.1.1.2
  have s1c : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2 := hH5.1.1.2
  have s1d : a + b + c + d > 0 := hH5.1.2
  -- 2. mun:divides-sum, from 1
  have s2 : (8 : ℤ) ∣ a - 5 + (b - 5) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := (8 : ℤ)) (a := a - 5) (b := b - 5) s1a s1b)
  -- 3. contradiction
  have s3 : a + b ≠ 0 := by
    intro hS
    -- 3.1. algebra, from S
    have s3_1 : a - 5 + (b - 5) = -10 := by linear_combination hS
    -- 3.2. substitute (a − 5) + (b − 5) = −10 (line 3.1) into line 2
    have s3_2 : (8 : ℤ) ∣ (-10 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t)) s3_1 s2; revert hyp; norm_num)
    exact absurd s3_2 (by norm_num)
  -- 4. lem:pair-sum-positive, from 1, 3
  exact (Parley.Proofs.Annals.TouchingCircles.PairSumPositive.pair_sum_positive (a := a) (b := b) (c := c) (d := d) s1c s1d s3)

end Parley.Proofs.Annals.TouchingCircles.SidesSum
