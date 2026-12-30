module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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
public import Parley.Items.Tests.Elaborator.AMeaningOfSeveralSentences

/-! Written from tests/elaborator/a-meaning-of-several-sentences.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMeaningOfSeveralSentences.AGroupOfPowers

theorem a_group_of_powers {G : Type*} [Group G] (c : G) (hH2 : c ∈ (Set.univ : Set G)) (d : G) (hH3 : d ∈ (Set.univ : Set G)) (hH4 : ∀ g ∈ (Set.univ : Set G), ∃ m : ℤ, ∃ n : ℤ, g = c ^ m * d ^ n) :
    ((c ∈ (Set.univ : Set G) ∧ d ∈ (Set.univ : Set G)) ∧ (∀ g ∈ (Set.univ : Set G), ∃ m : ℤ, ∃ n : ℤ, g = c ^ m * d ^ n)) := by
  -- 1. D2, from H2, H3, H4
  exact ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, hH4⟩

end Parley.Tests.Elaborator.AMeaningOfSeveralSentences.AGroupOfPowers
