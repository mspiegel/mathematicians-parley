module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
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

/-! Written from tests/elaborator/raised-exponents.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RaisedExponents.ARaisedNegativeNumeral

theorem a_raised_negative_numeral (x : ℝ) (hH2 : x ≠ 0) (hH3 : x ^ (-2 : ℤ) = 1) :
    x ^ (-2 : ℤ) = 1 := by
  -- 1. restate H3
  exact hH3

end Parley.Tests.Elaborator.RaisedExponents.ARaisedNegativeNumeral
