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

/-! Written from tests/elaborator/a-group-there-is.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AGroupThereIs.AGroupTaken

theorem a_group_taken.{u} (hH1 : ∃ P : Type u, ∃ _ : Group P, ∀ g ∈ (Set.univ : Set P), g ^ (2 : ℤ) = (1 : P)) :
    (∃ Q : Type u, ∃ _ : Group Q, ∀ g ∈ (Set.univ : Set Q), g ^ (2 : ℤ) = (1 : Q)) := by
  -- 1. obtain K, c from H1
  obtain ⟨K, _, s1⟩ := hH1
  -- 2. exhibit, from 1
  exact ⟨K, inferInstance, s1⟩

end Parley.Tests.Elaborator.AGroupThereIs.AGroupTaken
