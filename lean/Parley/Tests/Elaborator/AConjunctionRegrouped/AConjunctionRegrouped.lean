module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-conjunction-regrouped.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AConjunctionRegrouped.AConjunctionRegrouped

theorem a_conjunction_regrouped (x : ℝ) (y : ℝ) (hH3 : x > 0 ∧ y > 0 ∧ x < y) :
    ((x > 0 ∧ y > 0) ∧ x < y) := by
  -- 1. restate H3
  exact ⟨⟨hH3.1, hH3.2.1⟩, hH3.2.2⟩

end Parley.Tests.Elaborator.AConjunctionRegrouped.AConjunctionRegrouped
