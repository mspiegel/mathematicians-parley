module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/arguments-equal-by-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.AValueOfTwoArgumentsCitedAtArgumentsEqualByAlgebra

theorem a_value_of_two_arguments_cited_at_arguments_equal_by_algebra (V : ℝ → ℝ → ℝ) (hD1 : ∀ a : ℝ, ∀ b : ℝ, V a b = a + b) (x : ℝ) (y : ℝ) (hH3 : V x (y + 2 * x - x - x) = 3) :
    2 * V x y = 6 := by
  -- 1. D1
  have s1 : V x y = x + y := by simp (disch := omega) only [hD1]
  -- 2. algebra, from H3
  linear_combination (norm := (rw [show V x (y + 2 * x - x - x) = V x y by ring_nf]; ring1)) (2) * hH3

end Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.AValueOfTwoArgumentsCitedAtArgumentsEqualByAlgebra
