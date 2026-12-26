module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Divisibility.SquareTimesDistinctPrimes

/-! Written from tests/stdlib/divisibility.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Divisibility.ASquareTimesDifferentPrimes

theorem a_square_times_different_primes (m : ℤ) (hH1 : 0 < m) :
    (∃ Z ∈ 𝒫 {q ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime q.toNat ∧ q ∣ m}, ∃ t : ℤ, 0 < t ∧ m = (∏ᶠ z ∈ Z, (z : ℤ)) * t ^ 2) := by
  -- 1. thm:square-times-distinct-primes n := m
  exact (Parley.Stdlib.Divisibility.SquareTimesDistinctPrimes.square_times_distinct_primes (n := m) hH1)

end Parley.Tests.Stdlib.Divisibility.ASquareTimesDifferentPrimes
