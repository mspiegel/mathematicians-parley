module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-square-in-a-divisor-said-nonzero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASquareInADivisorSaidNonzero.ARequiresLineAtAnIntervalMember

theorem a_requires_line_at_an_interval_member :
    (∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True) := by
  -- 1. proof
  have s1 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by
    intro x
    -- 1.1. mun:square-nonneg
    have s1_1 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 1.2. inequalities, from 1.1
    linarith only [s1_1]
  -- 2. proof
  have r35_1 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by exact s1
  intro x hK2
  -- 2.1. membership
  have r40_1 : 1 + x ^ 2 > 0 := s1 x
  exact trivial

end Parley.Tests.Elaborator.ASquareInADivisorSaidNonzero.ARequiresLineAtAnIntervalMember
