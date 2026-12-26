module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-disequality-moved-by-rows.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADisequalityMovedByRows.ANegativeMultiple

theorem a_negative_multiple (d : ℝ) (x : ℝ) (hH3 : -(3 * d) ≠ 6 * x) :
    d + 2 * x ≠ 0 := by
  -- 1. inequalities
  exact fun hyp => hH3 (by linarith only [hyp])

end Parley.Tests.Elaborator.ADisequalityMovedByRows.ANegativeMultiple
