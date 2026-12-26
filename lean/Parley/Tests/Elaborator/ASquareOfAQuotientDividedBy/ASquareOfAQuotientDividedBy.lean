module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-square-of-a-quotient-divided-by.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASquareOfAQuotientDividedBy.ASquareOfAQuotientDividedBy

theorem a_square_of_a_quotient_divided_by (m : ℤ) (hH1 : 0 < m) (k : ℤ) (hH2 : 0 < k) (c : ℝ) (hH4 : c > 0) :
    1 / ((k : ℝ) * c / (2 * (m : ℝ) + 1)) ^ 2 = (2 * (m : ℝ) + 1) ^ 2 / c ^ 2 * (1 / (k : ℝ) ^ 2) := by
  -- 1. algebra
  have r10_1 : c > 0 := by exact hH4
  have hz1 : 2 * (m : ℝ) + 1 ≠ 0 := (by positivity); have hz2 : (k : ℝ) ≠ 0 := (by positivity); have hz3 : c ≠ 0 := r10_1.ne'; field

end Parley.Tests.Elaborator.ASquareOfAQuotientDividedBy.ASquareOfAQuotientDividedBy
