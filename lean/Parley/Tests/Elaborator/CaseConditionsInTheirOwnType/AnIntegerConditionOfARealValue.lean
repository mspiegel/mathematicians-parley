module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/case-conditions-in-their-own-type.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.AnIntegerConditionOfARealValue

theorem an_integer_condition_of_a_real_value (n : ℤ) (f : ℤ → ℝ) (hD1 : ∀ k : ℤ, f k = @ite _ (k = 0) (Classical.propDecidable (k = 0)) (Real.sqrt (2 : ℝ)) 1) (hH2 : n = 0) :
    f n = Real.sqrt (2 : ℝ) := by
  -- 1. D1, from H2
  simp (disch := omega) only [hD1 _, ↓ite_eq_left hH2]

end Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.AnIntegerConditionOfARealValue
