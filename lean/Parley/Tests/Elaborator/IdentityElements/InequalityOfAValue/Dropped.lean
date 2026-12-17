module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/identity-elements/inequality-of-a-value.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.InequalityOfAValue.Dropped

theorem dropped (f : ℤ → ℝ) (j : ℤ) (c : ℝ) (hH4 : f (j + 0) ≤ c) :
    f j ≤ c + 1 := by
  -- 1. inequalities, from H4
  linarith only [(show f j ≤ c by simpa only [add_zero] using hH4)]

end Parley.Tests.Elaborator.IdentityElements.InequalityOfAValue.Dropped
