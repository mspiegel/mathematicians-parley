module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Tests.Elaborator.AClaimFollowedByIsAlso

/-! Written from tests/elaborator/a-claim-followed-by-is-also.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AClaimFollowedByIsAlso.AnEvenSquareWrittenOut

theorem an_even_square_written_out (m : ℤ) (hH1 : 0 < m) (hH2 : 0 < m ∧ (∃ k : ℤ, 0 < k ∧ m = (2 * k) ^ 2)) :
    (∃ k : ℤ, 0 < k ∧ m = (2 * k) ^ 2) := by
  -- 1. D1, from H2
  have s1 : 0 < m ∧ (∃ k : ℤ, 0 < k ∧ m = (2 * k) ^ 2) := ⟨hH2.1, hH2.2⟩
  -- 2. restate 1
  exact s1.2

end Parley.Tests.Elaborator.AClaimFollowedByIsAlso.AnEvenSquareWrittenOut
