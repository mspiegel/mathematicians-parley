module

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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/an-exhibit-from-an-and.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnExhibitFromAnAnd.TwoWitnessesFromAnAnd

theorem two_witnesses_from_an_and {α : Type*} [Nonempty α] (V : Set α) (b : α) (hH2 : b ∈ V) (a : α) (hH3 : a ∈ V \ ({b} : Set α)) :
    (∃ x ∈ V, ∃ y ∈ V, ¬ x = y) := by
  -- 1. mun:remove-member u := a, Y := V, a := b, from H3
  have s1 : a ∈ V ∧ ¬ a = b := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := V) (a := b) (u := a))).mp hH3).1, by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := V) (a := b) (u := a))).mp hH3).2⟩
  -- 2. exhibit, from H2, 1
  exact ⟨b, hH2, a, s1.1, Ne.symm s1.2⟩

end Parley.Tests.Elaborator.AnExhibitFromAnAnd.TwoWitnessesFromAnAnd
