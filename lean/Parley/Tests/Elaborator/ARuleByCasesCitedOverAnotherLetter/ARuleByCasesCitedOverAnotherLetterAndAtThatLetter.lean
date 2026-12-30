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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar
public import Parley.Tests.Elaborator.ARuleByCasesCitedOverAnotherLetter.ASwapIsAFunction

/-! Written from tests/elaborator/a-rule-by-cases-cited-over-another-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARuleByCasesCitedOverAnotherLetter.ARuleByCasesCitedOverAnotherLetterAndAtThatLetter

theorem a_rule_by_cases_cited_over_another_letter_and_at_that_letter {α : Type*} [Nonempty α] (A : Set α) (i : α) (hH2 : i ∈ A) (d : α) (hH3 : d ∈ A) :
    (∃ f : α → α, Set.MapsTo f A A ∧ f i = d) := by
  set! r : α → α := fun y : α => @ite _ (y = i) (Classical.propDecidable (y = i)) d y with hD1
  -- 1. lem:a-swap-is-a-function a := i, b := d, from D1, H2, H3
  have s1a : Set.MapsTo r A A := by exact (Parley.Tests.Elaborator.ARuleByCasesCitedOverAnotherLetter.ASwapIsAFunction.a_swap_is_a_function (A := A) (a := i) hH2 (b := d) hH3 (s := (fun i' : α => @ite _ (i' = i) (Classical.propDecidable (i' = i)) d i')) (fun _ _ => rfl)).1
  have s1b : r i = d := by exact (Parley.Tests.Elaborator.ARuleByCasesCitedOverAnotherLetter.ASwapIsAFunction.a_swap_is_a_function (A := A) (a := i) hH2 (b := d) hH3 (s := (fun i' : α => @ite _ (i' = i) (Classical.propDecidable (i' = i)) d i')) (fun _ _ => rfl)).2
  -- 2. exhibit, from 1
  exact ⟨r, s1a, s1b⟩

end Parley.Tests.Elaborator.ARuleByCasesCitedOverAnotherLetter.ARuleByCasesCitedOverAnotherLetterAndAtThatLetter
