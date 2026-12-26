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

namespace Parley.Proofs.Annals.TouchingCircles.SumAfterSwap

theorem sum_after_swap (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) (hH6 : a + b + c + d > 0) (hH7 : b ≠ 0) :
    2 * (b + c + d) - a + b + c + d > 0 := by
  -- 1. mun:square-positive, from H7
  have s1 : b ^ 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_positive (x := b) hH7)
  -- 2. mun:square-nonneg
  have s2 : c ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := c))
  -- 3. mun:square-nonneg
  have s3 : d ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := d))
  -- 4. mun:square-nonneg
  have s4 : (b + c + d) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := b + c + d))
  -- 5. inequalities, from 1, 2, 3, 4
  have s5 : (b + c + d) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 > 0 := by linarith only [s1, s2, s3, s4]
  -- 6. inequalities
  have s6 : 2 * ((b + c + d) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) > 0 := by linarith only [s5]
  -- 7. calculation
  have s7 : (a + b + c + d) * (2 * (b + c + d) - a + b + c + d) > 0 := by
    calc (a + b + c + d) * (2 * (b + c + d) - a + b + c + d) = 2 * ((b + c + d) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by linear_combination (-1) * hH5
      _ > 0 := s6
  -- 8. mun:factor-positive, from 7
  have r120_1 : a + b + c + d ≥ 0 := by linarith only [hH6]
  exact (Parley.Items.Stdlib.Numbers.mun_factor_positive (a := a + b + c + d) (b := 2 * (b + c + d) - a + b + c + d) r120_1 s7)

end Parley.Proofs.Annals.TouchingCircles.SumAfterSwap
