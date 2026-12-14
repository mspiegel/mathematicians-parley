module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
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

namespace Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.ConditionsInTwoTypesOfOneDefine

theorem conditions_in_two_types_of_one_define (y : ℝ) (n : ℤ) (f : ℤ → ℚ) (hD1 : ∀ k : ℤ, f k = (@ite _ (y = Real.sqrt (2 : ℝ)) (Classical.propDecidable (y = Real.sqrt (2 : ℝ))) (1 / 2) (@ite _ (k = 0) (Classical.propDecidable (k = 0)) (1 / 3) (1 / 4)) : ℚ)) (hH3 : y ≠ Real.sqrt (2 : ℝ)) (hH4 : n = 0) :
    f n = 1 / 3 := by
  -- 1. D1, from H3, H4
  simp (disch := omega) only [hD1 _, ↓ite_eq_right hH3, ↓ite_eq_left hH4]

end Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.ConditionsInTwoTypesOfOneDefine
