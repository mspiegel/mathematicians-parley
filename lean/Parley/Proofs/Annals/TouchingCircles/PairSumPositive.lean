module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Annals.TouchingCircles.PairTimesSumPositive

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.PairSumPositive

lemma pair_sum_positive (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) (hH6 : a + b + c + d > 0) (hH7 : a + b ≠ 0) :
    a + b > 0 := by
  -- 1. lem:pair-times-sum-positive, from H5, H7
  have s1 : (a + b) * (a + b + c + d) > 0 := by exact (Parley.Proofs.Annals.TouchingCircles.PairTimesSumPositive.pair_times_sum_positive (a := a) (b := b) (c := c) (d := d) hH5 hH7)
  -- 2. substitute
  have s2 : (a + b + c + d) * (a + b) > 0 := by
    have c1 : (a + b) * (a + b + c + d) = (a + b + c + d) * (a + b) := by ring1
    have row1 : (a + b + c + d) * (a + b) > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) c1 s1
    exact row1
  -- 3. mun:factor-positive, from 2
  have r342_1 : a + b + c + d ≥ 0 := by linarith only [hH6]
  exact (Parley.Items.Stdlib.Numbers.mun_factor_positive (a := a + b + c + d) (b := a + b) r342_1 s2)

end Parley.Proofs.Annals.TouchingCircles.PairSumPositive
