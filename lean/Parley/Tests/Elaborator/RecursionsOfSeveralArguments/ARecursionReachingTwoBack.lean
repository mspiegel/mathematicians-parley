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

namespace Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionReachingTwoBack

theorem a_recursion_reaching_two_back (F : ℤ → ℤ) (hD1 : F 0 = (0 : ℤ) ∧ F 1 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 2) = F (k + 1) + F k)) :
    F 2 = 1 := by
  -- 1. D1
  have s1 : F 2 = F 1 + F 0 := by have hyp := hD1.2.2 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : F 1 = 1 := by have hyp := hD1.2.1; ring_nf at hyp ⊢; linarith
  -- 3. D1
  have s3 : F 0 = 0 := by have hyp := hD1.1; ring_nf at hyp ⊢; linarith
  -- 4. algebra, from 1, 2, 3
  linear_combination s1 + s2 + s3

end Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionReachingTwoBack
