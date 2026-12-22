module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-claim-followed-by-is-also.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.AClaimFollowedByIsAlso

theorem def_even_square {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (n : K) :
    (∃ m : ℤ, 0 < m ∧ (m : K) = n) ∧ (∃ k : ℤ, 0 < k ∧ n = (2 * (k : K)) ^ 2) ↔ (∃ m : ℤ, 0 < m ∧ (m : K) = n) ∧ (∃ k : ℤ, 0 < k ∧ n = (2 * (k : K)) ^ 2) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.AClaimFollowedByIsAlso
