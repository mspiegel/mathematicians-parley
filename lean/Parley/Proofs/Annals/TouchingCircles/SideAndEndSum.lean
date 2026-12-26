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

namespace Parley.Proofs.Annals.TouchingCircles.SideAndEndSum

theorem side_and_end_sum (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) :
    a + c > 0 := by
  -- 1. D1, from H5
  have s1a : (8 : ℤ) ∣ a - 5 := hH5.1.1.1.1.1.1
  have s1b : (4 : ℤ) ∣ c := hH5.1.1.1.1.2
  have s1c : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2 := hH5.1.1.2
  have s1d : a + b + c + d > 0 := hH5.1.2
  -- 2. arithmetic
  have s2 : (4 : ℤ) ∣ (8 : ℤ) := by norm_num
  -- 3. mun:divides-transitive, from 1, 2
  have s3 : (4 : ℤ) ∣ a - 5 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := (4 : ℤ)) (e := (8 : ℤ)) (n := a - 5) s2 s1a)
  -- 4. mun:divides-sum, from 1, 3
  have s4 : (4 : ℤ) ∣ a - 5 + c := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := (4 : ℤ)) (a := a - 5) (b := c) s3 s1b)
  -- 5. contradiction
  have s5 : a + c ≠ 0 := by
    intro hS
    -- 5.1. algebra, from S
    have s5_1 : a - 5 + c = -5 := by linear_combination hS
    -- 5.2. substitute (a − 5) + c = −5 (line 5.1) into line 4
    have s5_2 : (4 : ℤ) ∣ (-5 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => (4 : ℤ) ∣ t)) s5_1 s4; revert hyp; norm_num)
    exact absurd s5_2 (by norm_num)
  -- 6. algebra, from 1
  have s6 : 2 * (a ^ 2 + c ^ 2 + b ^ 2 + d ^ 2) = (a + c + b + d) ^ 2 := by linear_combination s1c
  -- 7. inequalities, from 1
  have s7 : a + c + b + d > 0 := by linarith only [s1d]
  -- 8. lem:pair-sum-positive, from 5, 6, 7
  exact (Parley.Proofs.Annals.TouchingCircles.PairSumPositive.pair_sum_positive (a := a) (b := c) (c := b) (d := d) s6 s7 s5)

end Parley.Proofs.Annals.TouchingCircles.SideAndEndSum
