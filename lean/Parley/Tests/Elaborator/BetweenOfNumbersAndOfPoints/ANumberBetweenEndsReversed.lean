module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Reasoning

/-! Written from tests/elaborator/between-of-numbers-and-of-points.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.BetweenOfNumbersAndOfPoints.ANumberBetweenEndsReversed

theorem a_number_between_ends_reversed (c : ℝ) (x : ℝ) (ξ : ℝ) (hH4 : x < ξ) (hH5 : ξ < c) :
    (c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c) := by
  -- 1. join H4, H5
  have s1 : x < ξ ∧ ξ < c := ⟨hH4, hH5⟩
  -- 2. mun:or-right, from 1
  have s2 : c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c := by exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := c < ξ ∧ ξ < x) (Q := x < ξ ∧ ξ < c) s1)
  -- 3. def:between-numbers, from 2
  exact s2

end Parley.Tests.Elaborator.BetweenOfNumbersAndOfPoints.ANumberBetweenEndsReversed
