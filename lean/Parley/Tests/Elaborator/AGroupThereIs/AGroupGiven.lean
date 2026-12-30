module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-group-there-is.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AGroupThereIs.AGroupGiven

theorem a_group_given.{u} {G : Type u} [Group G] (hH2 : ∀ g ∈ (Set.univ : Set G), g ^ (2 : ℤ) = (1 : G)) :
    (∃ P : Type u, ∃ _ : Group P, ∀ g ∈ (Set.univ : Set P), g ^ (2 : ℤ) = (1 : P)) := by
  -- 1. exhibit, from H1, H2
  exact ⟨G, inferInstance, hH2⟩

end Parley.Tests.Elaborator.AGroupThereIs.AGroupGiven
