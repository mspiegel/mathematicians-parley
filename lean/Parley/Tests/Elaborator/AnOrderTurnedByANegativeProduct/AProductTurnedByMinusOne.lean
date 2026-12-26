module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/an-order-turned-by-a-negative-product.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnOrderTurnedByANegativeProduct.AProductTurnedByMinusOne

theorem a_product_turned_by_minus_one (a : ℝ) (b : ℝ) (v : ℝ) (hH4 : -v ≤ a * b) :
    -a * b ≤ v := by
  -- 1. inequalities
  linarith only [hH4]

end Parley.Tests.Elaborator.AnOrderTurnedByANegativeProduct.AProductTurnedByMinusOne
