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
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/a-function-of-three-arguments.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionOfThreeArguments.AFunctionOfThreeArguments

theorem a_function_of_three_arguments (x : ℝ) :
    x * 2 + 1 = 2 * x + 1 := by
  -- 1. calculation
  calc x * 2 + 1 = x * 2 + 1 := rfl
    _ = 2 * x + 1 := by ring1

end Parley.Tests.Elaborator.AFunctionOfThreeArguments.AFunctionOfThreeArguments
