module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/conditions-shown-through-absolute-values.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ConditionsShownThroughAbsoluteValues.ADivisorUnderItsOwnBinder

theorem a_divisor_under_its_own_binder (c : ℝ) (hH2 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < 1 → (x - c) / (x - c) = 1) :
    (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < 1 → (x - c) / (x - c) = 1) := by
  -- 1. restate H2
  exact hH2

end Parley.Tests.Elaborator.ConditionsShownThroughAbsoluteValues.ADivisorUnderItsOwnBinder
