module

public import Mathlib.Analysis.Complex.Exponential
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Exponential.ExpIncreasing

/-! Written from tests/stdlib/exponential.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Exponential.ExpInOrder

theorem exp_in_order (y : ℝ) (hH2 : y ≤ 5) :
    Real.exp y ≤ Real.exp (5 : ℝ) := by
  -- 1. thm:exp-increasing a := y, b := 5, from H2
  exact (Parley.Stdlib.Exponential.ExpIncreasing.exp_increasing (a := y) (b := (5 : ℝ)) hH2)

end Parley.Tests.Stdlib.Exponential.ExpInOrder
