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
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.PairTimesSumPositive

lemma pair_times_sum_positive (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) (hH6 : a + b ≠ 0) :
    (a + b) * (a + b + c + d) > 0 := by
  -- 1. mun:square-positive, from H6
  have s1 : (a + b) ^ 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_positive (x := a + b) hH6)
  -- 2. inequalities
  have s2 : 2 * (a + b) ^ 2 > 0 := by linarith only [s1]
  -- 3. mun:square-nonneg
  have s3 : (a - b) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := a - b))
  -- 4. mun:square-nonneg
  have s4 : (c - d) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := c - d))
  -- 5. inequalities, from 2, 3, 4
  have s5 : 2 * (a + b) ^ 2 + (a - b) ^ 2 + (c - d) ^ 2 > 0 := by linarith only [s2, s3, s4]
  -- 6. calculation
  have s6 : 2 * ((a + b) * (a + b + c + d)) > 0 := by
    calc 2 * ((a + b) * (a + b + c + d)) = 2 * (a + b) ^ 2 + (a - b) ^ 2 + (c - d) ^ 2 := by linear_combination (-1) * hH5
      _ > 0 := s5
  -- 7. inequalities
  linarith only [s6]

end Parley.Proofs.Annals.TouchingCircles.PairTimesSumPositive
