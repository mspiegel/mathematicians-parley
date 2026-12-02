module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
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
public import Parley.Tests.Elaborator.AnItemLetterNothingFixes.ALemmaWithAnUnusedMap

/-! Written from tests/elaborator/an-item-letter-nothing-fixes.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnItemLetterNothingFixes.CitingItGivingNoMap

theorem citing_it_giving_no_map {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (B : Set β) (f : α → β) (hH3 : Set.MapsTo f A B) (W : Set α) (hH4 : W ⊆ A) (X : Set α) (hH5 : X ⊆ A) :
    (∀ t ∈ W, t ∈ W ∪ X) := by
  -- 1. thm:a-lemma-with-an-unused-map, from H4, H5
  exact (Parley.Tests.Elaborator.AnItemLetterNothingFixes.ALemmaWithAnUnusedMap.a_lemma_with_an_unused_map (A := A) (B := Set.univ) (f := id) (Set.mapsTo_univ _ _) (W := W) hH4 (X := X) hH5)

end Parley.Tests.Elaborator.AnItemLetterNothingFixes.CitingItGivingNoMap
