module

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

namespace Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionOfTwoIndices

theorem a_recursion_of_two_indices (B : ℤ → ℤ → ℤ) (hD1 : (∀ n : ℤ, 0 ≤ n → B n 0 = (1 : ℤ)) ∧ (∀ k : ℤ, 0 ≤ k → B 0 (k + 1) = (0 : ℤ)) ∧ (∀ n : ℤ, 0 ≤ n → (∀ k : ℤ, 0 ≤ k → B (n + 1) (k + 1) = B n k + B n (k + 1)))) :
    B 1 1 = 1 := by
  -- 1. D1
  have s1 : B 1 1 = B 0 0 + B 0 1 := by have hyp := hD1.2.2 (0 : ℤ) (by norm_num) (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : B 0 0 = 1 := by have hyp := hD1.1 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 3. D1
  have s3 : B 0 1 = 0 := by have hyp := hD1.2.1 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 4. algebra, from 1, 2, 3
  linear_combination s1 + s2 + s3

end Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionOfTwoIndices
