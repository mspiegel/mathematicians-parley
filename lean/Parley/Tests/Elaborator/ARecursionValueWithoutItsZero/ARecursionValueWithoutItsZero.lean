module

public import Mathlib.Algebra.Group.Monoid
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

/-! Written from tests/elaborator/a-recursion-value-without-its-zero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARecursionValueWithoutItsZero.ARecursionValueWithoutItsZero

theorem a_recursion_value_without_its_zero (F : ℤ → ℤ) (hD1 : F 0 = (0 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = F k + 2)) :
    F (0 + 1) = 2 := by
  -- 1. D1
  have s1 : F 0 = 0 := by have hyp := hD1.1; ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : F 1 = F 0 + 2 := by have hyp := hD1.2 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 3. algebra, from 1, 2
  refine (show F (0 + 1) = 2 ↔ F 1 = 2 by simp only [zero_add]).mpr ?_
  linear_combination s1 + s2

end Parley.Tests.Elaborator.ARecursionValueWithoutItsZero.ARecursionValueWithoutItsZero
