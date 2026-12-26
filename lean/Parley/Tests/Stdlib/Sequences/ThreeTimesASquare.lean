module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Stdlib.Sequences.LimitMultiple

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.ThreeTimesASquare

theorem three_times_a_square (u : ℤ → ℝ) (P : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u n ^ 2 - P) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (3 * u n ^ 2 - 3 * P) < ε))) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. thm:limit-multiple a := (m ∈ ℕ ↦ u(m)²), c := 3, L := P, from H3
  exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun m : ℤ => u m ^ 2)) (c := (3 : ℝ)) (L := P) hH3)

end Parley.Tests.Stdlib.Sequences.ThreeTimesASquare
