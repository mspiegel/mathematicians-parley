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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/an-item-letter-nothing-fixes.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnItemLetterNothingFixes.ALemmaWithAnUnusedMap

theorem a_lemma_with_an_unused_map {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (B : Set β) (f : α → β) (hH3 : Set.MapsTo f A B) (W : Set α) (hH4 : W ⊆ A) (X : Set α) (hH5 : X ⊆ A) :
    (∀ t ∈ W, t ∈ W ∪ X) := by
  -- 1. proof
  intro t hK1
  -- 1.1. mun:in-union-left Y := W, Z := X, from K1
  exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := W) (Z := X) (u := t) hK1)

end Parley.Tests.Elaborator.AnItemLetterNothingFixes.ALemmaWithAnUnusedMap
