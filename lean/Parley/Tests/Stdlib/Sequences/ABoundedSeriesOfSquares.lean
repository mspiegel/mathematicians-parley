module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Stdlib.Sequences.NonnegativeSeriesConverges

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.ABoundedSeriesOfSquares

theorem a_bounded_series_of_squares (p : ℤ → ℝ) (hH2 : ∀ j : ℤ, 0 < j → p j ^ 2 ≥ 0) (hH3 : ∀ m : ℤ, 0 < m → (∑ j ∈ Finset.Icc (1 : ℤ) m, (p j ^ 2 : ℝ)) ≤ 6) :
    (∃ Q : ℝ, ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs ((∑ j ∈ Finset.Icc (1 : ℤ) n, (p j ^ 2 : ℝ)) - Q) < ε))) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. thm:nonnegative-series-converges t := (j ∈ ℕ ↦ p(j)²), B := 6, from H2, H3
  exact (Parley.Stdlib.Sequences.NonnegativeSeriesConverges.nonnegative_series_converges (t := (fun j : ℤ => p j ^ 2)) hH2 (B := (6 : ℝ)) hH3)

end Parley.Tests.Stdlib.Sequences.ABoundedSeriesOfSquares
