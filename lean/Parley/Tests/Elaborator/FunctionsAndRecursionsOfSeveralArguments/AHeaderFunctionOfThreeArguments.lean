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

/-! Written from tests/elaborator/functions-and-recursions-of-several-arguments.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.AHeaderFunctionOfThreeArguments

theorem a_header_function_of_three_arguments (W : ℝ → ℝ → ℝ → ℝ) (hD1 : ∀ a : ℝ, ∀ b : ℝ, ∀ c : ℝ, W a b c = a * b + c) (x : ℝ) :
    W x 2 1 = 2 * x + 1 := by
  -- 1. D1
  have s1 : W x 2 1 = x * 2 + 1 := by simp (disch := omega) only [hD1]
  -- 2. calculation
  calc W x 2 1 = x * 2 + 1 := s1
    _ = 2 * x + 1 := by ring1

end Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.AHeaderFunctionOfThreeArguments
