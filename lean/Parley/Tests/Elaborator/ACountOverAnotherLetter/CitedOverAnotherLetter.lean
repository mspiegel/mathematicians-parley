module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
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
public import Parley.Tests.Elaborator.ACountOverAnotherLetter.AtMostTwoPositive

/-! Written from tests/elaborator/a-count-over-another-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ACountOverAnotherLetter.CitedOverAnotherLetter

theorem cited_over_another_letter (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (hH2 : {b ∈ X | b > 0}.Finite) (hH3 : ({b ∈ X | b > 0}.ncard : ℤ) ≤ 2) :
    {b ∈ X | b > 0} ⊆ X ∧ ({b ∈ X | b > 0}.ncard : ℤ) ≤ 2 := by
  -- 1. thm:at-most-two-positive, from H1, H3
  have s1a : {b ∈ X | b > 0} ⊆ X := by exact (Parley.Tests.Elaborator.ACountOverAnotherLetter.AtMostTwoPositive.at_most_two_positive (X := X) hH1 (by (have hyp := hH3; rw [← Set.Finite.cast_ncard_eq ((hH2 : ({x ∈ X | x > 0} : Set ℤ).Finite))]; exact_mod_cast hyp))).1
  have s1b : ({b ∈ X | b > 0}.ncard : ℤ) ≤ 2 := by (have hyp := (Parley.Tests.Elaborator.ACountOverAnotherLetter.AtMostTwoPositive.at_most_two_positive (X := X) hH1 (by (have hyp := hH3; rw [← Set.Finite.cast_ncard_eq ((hH2 : ({x ∈ X | x > 0} : Set ℤ).Finite))]; exact_mod_cast hyp))).2; simp only [← Set.Finite.cast_ncard_eq ((hH2 : ({b ∈ X | b > 0} : Set ℤ).Finite))] at hyp ⊢; exact_mod_cast hyp)
  exact ⟨s1a, s1b⟩

end Parley.Tests.Elaborator.ACountOverAnotherLetter.CitedOverAnotherLetter
