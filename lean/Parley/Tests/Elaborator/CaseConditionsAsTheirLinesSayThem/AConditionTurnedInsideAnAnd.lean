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

/-! Written from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.AConditionTurnedInsideAnAnd

theorem a_condition_turned_inside_an_and (x : ℝ) (y : ℝ) (f : ℝ → ℝ) (hD1 : ∀ t : ℝ, f t = @ite _ (t = 0 ∧ y = 0) (Classical.propDecidable (t = 0 ∧ y = 0)) 1 t) (hH3 : 0 = x ∧ y = 0) :
    f x = 1 := by
  -- 1. D1, from H3
  simp (disch := omega) only [hD1 _, ↓ite_eq_left ((and_congr eq_comm Iff.rfl).mp hH3)]

end Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.AConditionTurnedInsideAnAnd
