module

public import Counting
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Factorial.Basic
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
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/a-sum-of-naturals-for-all.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASumOfNaturalsForAll.AFactorialAmongRealNumbers

theorem a_factorial_among_real_numbers :
    0 ^ 0 * Real.exp (-0 : ℝ) = (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) := by
  -- 1. calculation
  have hv1 : Real.exp (-0 : ℝ) = 1 := by rw [congrArg Real.exp (show (-0 : ℝ) = 0 by ring1), Real.exp_zero]
  have hv2 : (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) = 1 := by norm_num [Nat.factorial]
  linear_combination hv1 + (-1) * hv2

end Parley.Tests.Elaborator.ASumOfNaturalsForAll.AFactorialAmongRealNumbers
