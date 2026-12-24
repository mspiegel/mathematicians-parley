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
public import Parley.Stdlib.Sequences.ConvergentAbsBounded

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.AConvergentBoundedOnBothSides

theorem a_convergent_bounded_on_both_sides (y : ℤ → ℝ) (M : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (y n - M) < ε))) :
    (∃ B : ℝ, ∀ m : ℤ, 0 < m → abs (y m) ≤ B) := by
  -- 1. thm:convergent-abs-bounded x := y, L := M, from H3
  exact (Parley.Stdlib.Sequences.ConvergentAbsBounded.convergent_abs_bounded (x := y) (L := M) hH3)

end Parley.Tests.Stdlib.Sequences.AConvergentBoundedOnBothSides
