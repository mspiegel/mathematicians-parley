module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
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
public import Mathlib.Tactic.Tauto

/-! Written from tests/elaborator/identity-elements/inspected-element.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.InspectedElement.Dropped

theorem dropped (a : ℝ) (b : ℝ) (x : ℝ) (hH3 : x ∈ ({a, b} : Set ℝ)) :
    (x = a + 0 ∨ x = b) := by
  -- 1. inspection, from H3
  refine (show x = a + 0 ∨ x = b ↔ x = a ∨ x = b by simp only [add_zero]).mpr ?_
  (have hyp := hH3; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)

end Parley.Tests.Elaborator.IdentityElements.InspectedElement.Dropped
