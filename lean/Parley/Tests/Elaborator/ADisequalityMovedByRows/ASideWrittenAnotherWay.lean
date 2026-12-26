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

namespace Parley.Tests.Elaborator.ADisequalityMovedByRows.ASideWrittenAnotherWay

theorem a_side_written_another_way (d : ℝ) (x : ℝ) (hH3 : (d + x) * (d + x) ≠ 0) :
    d * d + 2 * d * x + x * x ≠ 0 := by
  -- 1. inequalities
  exact fun hyp => hH3 (by linarith only [hyp])

end Parley.Tests.Elaborator.ADisequalityMovedByRows.ASideWrittenAnotherWay
