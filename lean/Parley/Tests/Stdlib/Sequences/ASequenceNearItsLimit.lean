module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Sequences.LimitByABound

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.ASequenceNearItsLimit

theorem a_sequence_near_its_limit (p : ℤ → ℝ) (d : ℤ → ℝ) (hH3 : ∀ m : ℤ, 0 < m → abs (p m - 4) ≤ d m) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (d n - 0) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (p n - 4) < ε))) := by
  -- 1. thm:limit-by-a-bound a := p, e := d, L := 4, from H1, H2, H3, H4
  exact (Parley.Stdlib.Sequences.LimitByABound.limit_by_a_bound (a := p) (e := d) (L := (4 : ℝ)) hH3 hH4)

end Parley.Tests.Stdlib.Sequences.ASequenceNearItsLimit
