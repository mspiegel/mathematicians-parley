module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/an-obtain-in-another-order.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnObtainInAnotherOrder.AnObtainInAnotherOrder

theorem an_obtain_in_another_order (a : ℤ) (hH2 : ∃ m : ℤ, (a < m ∧ 0 < m) ∧ m ^ 2 = 4) :
    (∃ m : ℤ, m ^ 2 = 4 ∧ a < m) := by
  -- 1. obtain m from H2
  obtain ⟨m, ⟨⟨s1b, s1c⟩, s1a⟩⟩ := hH2
  -- 2. exhibit, from 1
  exact ⟨m, ⟨s1a, s1b⟩⟩

end Parley.Tests.Elaborator.AnObtainInAnotherOrder.AnObtainInAnotherOrder
