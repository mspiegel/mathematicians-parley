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
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/functions-and-recursions-of-several-arguments.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.AFunctionOfTwoArgumentsAProofLets

theorem a_function_of_two_arguments_a_proof_lets (x : ℝ) :
    x * 3 + x = 4 * x := by
  set! U : ℝ → ℝ → ℝ := fun a : ℝ => fun b : ℝ => a * b + a with hD1
  -- 1. D1
  have s1 : U x 3 = x * 3 + x := by simp (disch := omega) only [hD1]
  -- 2. calculation
  have s2 : U x 3 = 4 * x := by
    calc U x 3 = x * 3 + x := s1
      _ = 4 * x := by ring1
  -- 3. calculation
  calc x * 3 + x = U x 3 := s1.symm
    _ = 4 * x := s2

end Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.AFunctionOfTwoArgumentsAProofLets
