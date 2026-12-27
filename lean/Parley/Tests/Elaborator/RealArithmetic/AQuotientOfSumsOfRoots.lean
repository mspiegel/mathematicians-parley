module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/real-arithmetic.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RealArithmetic.AQuotientOfSumsOfRoots

theorem a_quotient_of_sums_of_roots :
    (Real.sqrt (6 : ℝ) + Real.sqrt (2 : ℝ)) / (Real.sqrt (3 : ℝ) + 1) = Real.sqrt (2 : ℝ) := by
  -- 1. real arithmetic
  have r53_1 : Real.sqrt (3 : ℝ) + 1 ≠ 0 := by
    have hr3 : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    intro hyp
    have h0 : (-2 : ℝ) = 0 := (show (-2 : ℝ) = 0 by linear_combination (-Real.sqrt (3 : ℝ) + 1) * hyp + hr3)
    norm_num at h0
  have hv1 : Real.sqrt (6 : ℝ) = Real.sqrt (2 : ℝ) * Real.sqrt (3 : ℝ) := by rw [congrArg Real.sqrt (show (6 : ℝ) = 2 * 3 by ring1), Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num) 3]
  have hr3 : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hy1 : Real.sqrt (3 : ℝ) + 1 ≠ 0 := left_ne_zero_of_mul (show (Real.sqrt (3 : ℝ) + 1) * (-Real.sqrt (3 : ℝ) + 1) ≠ 0 by rw [(show (Real.sqrt (3 : ℝ) + 1) * (-Real.sqrt (3 : ℝ) + 1) = -2 by linear_combination (-1) * hr3)]; norm_num)
  have hv2 : (Real.sqrt (6 : ℝ) + Real.sqrt (2 : ℝ)) / (Real.sqrt (3 : ℝ) + 1) = Real.sqrt (2 : ℝ) := by rw [div_eq_iff hy1]; linear_combination hv1
  linear_combination hv2

end Parley.Tests.Elaborator.RealArithmetic.AQuotientOfSumsOfRoots
