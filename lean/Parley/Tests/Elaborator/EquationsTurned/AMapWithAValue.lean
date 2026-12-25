module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/equations-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.EquationsTurned.AMapWithAValue

theorem a_map_with_a_value {α : Type*} [Nonempty α] (A : Set α) (a : α) (hH2 : a ∈ A) (f : α → α) (hH3 : Set.MapsTo f A A) (hH4 : f a = a) :
    Set.MapsTo f A A ∧ f a = a := by
  -- 1. join H3, H4
  have s1a : Set.MapsTo f A A := hH3
  have s1b : f a = a := hH4
  exact ⟨s1a, s1b⟩

end Parley.Tests.Elaborator.EquationsTurned.AMapWithAValue
