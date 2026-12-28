module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-bound-letter-is-its-binders.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ABoundLetterIsItsBinders.ANumberAndThenAnElement

theorem a_number_and_then_an_element {G : Type*} [Group G] (hH2 : ∀ x : ℝ, x * x ≥ 0) (x : G) (hH3 : x ∈ (Set.univ : Set G)) (hH4 : x * x = (1 : G)) :
    x * x = (1 : G) := by
  -- 1. restate H4
  exact hH4

end Parley.Tests.Elaborator.ABoundLetterIsItsBinders.ANumberAndThenAnElement
