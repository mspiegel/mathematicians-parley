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

namespace Parley.Tests.Elaborator.AMeaningOfSeveralSentences.GatheredReadOut

theorem gathered_read_out (c : ℝ) (S : Set ℝ) (hH2 : S ⊆ (Set.univ : Set ℝ)) (hH3 : (S ⊆ (Set.univ : Set ℝ) ∧ c ∈ S) ∧ (∀ s ∈ S, s ≤ c)) (s : ℝ) (hH4 : s ∈ S) :
    s ≤ c := by
  -- 1. D1, from H3
  have s1a : S ⊆ (Set.univ : Set ℝ) := hH3.1.1
  have s1b : c ∈ S := hH3.1.2
  have s1c : ∀ t ∈ S, t ≤ c := hH3.2
  -- 2. instantiate t := s in line 1, from H4
  exact (s1c s hH4)

end Parley.Tests.Elaborator.AMeaningOfSeveralSentences.GatheredReadOut
