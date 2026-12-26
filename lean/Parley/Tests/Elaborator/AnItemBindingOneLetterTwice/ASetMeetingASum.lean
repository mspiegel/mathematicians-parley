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
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/an-item-binding-one-letter-twice.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnItemBindingOneLetterTwice.ASetMeetingASum

lemma a_set_meeting_a_sum (x : ℤ) (hH1 : 0 < x) (K : ℤ) (hH2 : 0 < K) (A : ℤ → Set ℤ) (hD2 : ∀ j : ℤ, 0 ≤ j → A j = {b ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ k : ℤ, k ∈ Finset.Icc 1 j ∧ k ∣ b}) :
    (∀ j : ℤ, 0 ≤ j → A j ∩ ({∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | (2 : ℤ) ∣ k}, (p : ℤ)} : Set ℤ) ⊆ A j) := by
  -- 1. mun:intersection-subset
  intro j h_j; (exact (Parley.Items.Stdlib.Sets.mun_intersection_subset (Y := A j) (Z := ({∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | (2 : ℤ) ∣ k}, (p : ℤ)} : Set ℤ))))

end Parley.Tests.Elaborator.AnItemBindingOneLetterTwice.ASetMeetingASum
