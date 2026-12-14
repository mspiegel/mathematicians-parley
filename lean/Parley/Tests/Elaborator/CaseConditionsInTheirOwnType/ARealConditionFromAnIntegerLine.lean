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

namespace Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.ARealConditionFromAnIntegerLine

theorem a_real_condition_from_an_integer_line (n : ℤ) (f : ℝ → ℝ) (hD1 : ∀ t : ℝ, f t = @ite _ (t = 0) (Classical.propDecidable (t = 0)) (Real.sqrt (2 : ℝ)) 1) (hH2 : n = 0) :
    f (n : ℝ) = Real.sqrt (2 : ℝ) := by
  -- 1. D1, from H2
  simp (disch := omega) only [hD1 _, ↓ite_eq_left (by exact_mod_cast hH2 : (n : ℝ) = 0)]

end Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.ARealConditionFromAnIntegerLine
