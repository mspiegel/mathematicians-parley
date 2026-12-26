module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/raised-exponents.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RaisedExponents.ARaisedProductExponent

theorem a_raised_product_exponent (x : ℝ) (n : ℤ) (hH2 : 0 ≤ n) (hH3 : x ^ (2 * n).toNat = 1) :
    x ^ (2 * n).toNat = 1 := by
  -- 1. restate H3
  exact hH3

end Parley.Tests.Elaborator.RaisedExponents.ARaisedProductExponent
