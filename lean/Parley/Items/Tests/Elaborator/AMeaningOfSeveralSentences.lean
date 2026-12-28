module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-meaning-of-several-sentences.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.AMeaningOfSeveralSentences

theorem def_gathered (S : Set ℝ) (c : ℝ) :
    (S ⊆ (Set.univ : Set ℝ) ∧ c ∈ S) ∧ (∀ s ∈ S, s ≤ c) ↔ (S ⊆ (Set.univ : Set ℝ) ∧ c ∈ S) ∧ (∀ s ∈ S, s ≤ c) :=
  Iff.rfl

theorem def_generated {P : Type*} [Group P] (a : P) (b : P) :
    (a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ (∀ g ∈ (Set.univ : Set P), ∃ m : ℤ, ∃ n : ℤ, g = a ^ m * b ^ n) ↔ (a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ (∀ g ∈ (Set.univ : Set P), ∃ m : ℤ, ∃ n : ℤ, g = a ^ m * b ^ n) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.AMeaningOfSeveralSentences
