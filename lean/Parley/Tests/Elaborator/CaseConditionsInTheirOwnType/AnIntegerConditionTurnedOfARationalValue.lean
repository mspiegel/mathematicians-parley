module

public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/case-conditions-in-their-own-type.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.AnIntegerConditionTurnedOfARationalValue

theorem an_integer_condition_turned_of_a_rational_value (n : ℤ) (f : ℤ → ℚ) (hD1 : ∀ k : ℤ, f k = (@ite _ (k = 0) (Classical.propDecidable (k = 0)) (1 / 2) (1 / 3) : ℚ)) (hH2 : 0 = n) :
    f n = 1 / 2 := by
  -- 1. D1, from H2
  simp (disch := omega) only [hD1 _, ↓ite_eq_left hH2.symm]

end Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.AnIntegerConditionTurnedOfARationalValue
