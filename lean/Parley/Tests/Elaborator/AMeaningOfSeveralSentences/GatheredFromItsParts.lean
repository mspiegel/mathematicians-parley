module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Tests.Elaborator.AMeaningOfSeveralSentences

/-! Written from tests/elaborator/a-meaning-of-several-sentences.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMeaningOfSeveralSentences.GatheredFromItsParts

theorem gathered_from_its_parts (S : Set ℝ) (hH1 : S ⊆ (Set.univ : Set ℝ)) (c : ℝ) (hH2 : c ∈ S) (hH3 : ∀ s ∈ S, s ≤ c) :
    ((S ⊆ (Set.univ : Set ℝ) ∧ c ∈ S) ∧ (∀ s ∈ S, s ≤ c)) := by
  -- 1. D1, from H1, H2, H3
  exact ⟨⟨hH1, hH2⟩, hH3⟩

end Parley.Tests.Elaborator.AMeaningOfSeveralSentences.GatheredFromItsParts
