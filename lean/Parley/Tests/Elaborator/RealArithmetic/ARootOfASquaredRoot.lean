module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/real-arithmetic.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RealArithmetic.ARootOfASquaredRoot

theorem a_root_of_a_squared_root :
    Real.sqrt (Real.sqrt (2 : ℝ) ^ 2) = Real.sqrt (2 : ℝ) := by
  -- 1. real arithmetic
  have r172_1 : Real.sqrt (2 : ℝ) ^ 2 ≥ 0 := by
    have hr2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hf1 : Real.sqrt (2 : ℝ) ^ 2 - 0 = 2 := by linear_combination hr2
    linarith only [hf1]
  have hr2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hv1 : Real.sqrt (Real.sqrt (2 : ℝ) ^ 2) = Real.sqrt (2 : ℝ) := by rw [congrArg Real.sqrt (show (Real.sqrt (2 : ℝ) ^ 2 : ℝ) = 2 by linear_combination hr2)]
  linear_combination hv1

end Parley.Tests.Elaborator.RealArithmetic.ARootOfASquaredRoot
