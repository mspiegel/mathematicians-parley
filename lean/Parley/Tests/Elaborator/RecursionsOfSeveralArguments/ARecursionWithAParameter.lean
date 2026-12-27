module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/recursions-of-several-arguments.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionWithAParameter

theorem a_recursion_with_a_parameter (P : ℝ → ℤ → ℝ) (hD1 : (∀ x : ℝ, P x 0 = (1 : ℝ)) ∧ (∀ x : ℝ, ∀ k : ℤ, 0 ≤ k → P x (k + 1) = P x k * x)) (y : ℝ) :
    P y 1 = y := by
  -- 1. D1
  have s1 : P y 1 = P y 0 * y := by have hyp := hD1.2 y (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : P y 0 = 1 := by have hyp := hD1.1 y; ring_nf at hyp ⊢; linarith
  -- 3. algebra, from 1, 2
  linear_combination s1 + (y) * s2

end Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionWithAParameter
