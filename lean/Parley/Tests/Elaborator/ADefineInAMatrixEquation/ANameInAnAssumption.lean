module

public import Mathlib.Algebra.Group.Monoid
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-define-in-a-matrix-equation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineInAMatrixEquation.ANameInAnAssumption

theorem a_name_in_an_assumption (x : ℝ) (y : ℝ) (hA1 : y = x * x + 1) :
    2 * y = 2 * x ^ 2 + 2 := by
  set! h : ℝ := x * x with hD1
  change y = h + 1 at hA1
  -- 1. algebra, from A1, D1
  simp only [hD1] at hA1
  linear_combination (2) * hA1

end Parley.Tests.Elaborator.ADefineInAMatrixEquation.ANameInAnAssumption
