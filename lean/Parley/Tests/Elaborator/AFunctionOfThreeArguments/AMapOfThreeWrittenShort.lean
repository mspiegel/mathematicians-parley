module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-function-of-three-arguments.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionOfThreeArguments.AMapOfThreeWrittenShort

theorem a_map_of_three_written_short (x : ℝ) (hH2 : (fun a : ℝ => fun b : ℝ => fun c : ℝ => a * b + c) x 2 1 = 3) :
    x * 2 + 1 = 3 := by
  -- 1. restate H2
  exact hH2

end Parley.Tests.Elaborator.AFunctionOfThreeArguments.AMapOfThreeWrittenShort
