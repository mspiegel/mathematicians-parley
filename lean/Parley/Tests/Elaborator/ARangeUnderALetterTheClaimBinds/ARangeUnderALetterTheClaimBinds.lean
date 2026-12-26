module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/a-range-under-a-letter-the-claim-binds.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARangeUnderALetterTheClaimBinds.ARangeUnderALetterTheClaimBinds

theorem a_range_under_a_letter_the_claim_binds (n : ℤ) (hH1 : 0 ≤ n) (a : ℤ → ℤ) :
    (∀ k : ℤ, k ∈ Finset.Icc (0 + 1) (n + 1) → a (k - 1 + 1) * 2 = a k * 2) := by
  -- 1. algebra
  refine (show (∀ k : ℤ, k ∈ Finset.Icc (0 + 1) (n + 1) → a (k - 1 + 1) * 2 = a k * 2) ↔ (∀ k : ℤ, k ∈ Finset.Icc 1 (n + 1) → a (k - 1 + 1) * 2 = a k * 2) by simp only [zero_add]).mpr ?_
  intro k h_k; rw [show a (k - 1 + 1) = a k by ring_nf]

end Parley.Tests.Elaborator.ARangeUnderALetterTheClaimBinds.ARangeUnderALetterTheClaimBinds
