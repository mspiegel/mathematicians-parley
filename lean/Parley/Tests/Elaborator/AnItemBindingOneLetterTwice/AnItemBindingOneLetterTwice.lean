module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Tests.Elaborator.AnItemBindingOneLetterTwice.ASetMeetingASum

/-! Written from tests/elaborator/an-item-binding-one-letter-twice.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnItemBindingOneLetterTwice.AnItemBindingOneLetterTwice

theorem an_item_binding_one_letter_twice (x : ℤ) (hH1 : 0 < x) (K : ℤ) (hH2 : 0 < K) :
    (∀ b : ℤ, 0 ≤ b → {r ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ g : ℤ, g ∈ Finset.Icc 1 b ∧ g ∣ r} ∩ ({∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | (2 : ℤ) ∣ k}, (p : ℤ)} : Set ℤ) ⊆ {r ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ g : ℤ, g ∈ Finset.Icc 1 b ∧ g ∣ r}) := by
  -- 1. lem:a-set-meeting-a-sum
  exact (Parley.Tests.Elaborator.AnItemBindingOneLetterTwice.ASetMeetingASum.a_set_meeting_a_sum (x := x) hH1 (K := K) hH2 (A := (fun j : ℤ => {b ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ k : ℤ, k ∈ Finset.Icc 1 j ∧ k ∣ b})) (fun _ _ => rfl))

end Parley.Tests.Elaborator.AnItemBindingOneLetterTwice.AnItemBindingOneLetterTwice
