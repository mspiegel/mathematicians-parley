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

/-! Written from tests/elaborator/a-claim-followed-by-is-also.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AClaimFollowedByIsAlso.AlsoOfAPhrase

theorem also_of_a_phrase (a : ℤ) (hH2 : ∃ m : ℤ, (0 < m ∧ (∃ k : ℤ, 0 < k ∧ m = (2 * k) ^ 2)) ∧ a < m) :
    (∃ m : ℤ, (0 < m ∧ (∃ k : ℤ, 0 < k ∧ m = (2 * k) ^ 2)) ∧ a < m) := by
  -- 1. restate H2
  have s1 : ∃ m : ℤ, (0 < m ∧ (∃ k : ℤ, 0 < k ∧ m = (2 * k) ^ 2)) ∧ a < m := by exact hH2
  -- 2. obtain m from line 1
  obtain ⟨m, ⟨s2a, s2b⟩⟩ := s1
  -- 3. exhibit, from 2
  exact ⟨m, ⟨s2a, s2b⟩⟩

end Parley.Tests.Elaborator.AClaimFollowedByIsAlso.AlsoOfAPhrase
