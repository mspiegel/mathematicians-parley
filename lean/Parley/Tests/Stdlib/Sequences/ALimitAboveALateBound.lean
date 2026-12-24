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
public import Parley.Stdlib.Sequences.LimitAtLeast

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.ALimitAboveALateBound

theorem a_limit_above_a_late_bound (y : ℤ → ℝ) (M : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (y n - M) < ε))) (C : ℝ) (K : ℤ) (hH5 : 0 < K) (hH6 : ∀ n : ℤ, 0 < n → n ≥ K → C ≤ y n) :
    C ≤ M := by
  -- 1. thm:limit-at-least x := y, L := M, B := C, N := K, from H3, H6
  exact (Parley.Stdlib.Sequences.LimitAtLeast.limit_at_least (x := y) (L := M) hH3 (B := C) (N := K) hH5 hH6)

end Parley.Tests.Stdlib.Sequences.ALimitAboveALateBound
