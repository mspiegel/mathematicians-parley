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
public import Parley.Stdlib.Sequences.MonotoneLimit

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.AnIncreasingBoundedSequenceConverges

theorem an_increasing_bounded_sequence_converges (y : ℤ → ℝ) (hH2 : ∀ m : ℤ, 0 < m → y m ≤ y (m + 1)) (C : ℝ) (hH4 : ∀ m : ℤ, 0 < m → y m ≤ C) :
    (∃ M : ℝ, ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (y n - M) < ε))) := by
  -- 1. thm:monotone-limit x := y, B := C, from H2, H4
  exact (Parley.Stdlib.Sequences.MonotoneLimit.monotone_limit (x := y) hH2 (B := C) hH4)

end Parley.Tests.Stdlib.Sequences.AnIncreasingBoundedSequenceConverges
