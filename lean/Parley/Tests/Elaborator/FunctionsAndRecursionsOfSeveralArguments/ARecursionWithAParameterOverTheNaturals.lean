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

/-! Written from tests/elaborator/functions-and-recursions-of-several-arguments.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.ARecursionWithAParameterOverTheNaturals

theorem a_recursion_with_a_parameter_over_the_naturals (S : ℤ → ℤ → ℤ) (hD1 : (∀ m : ℤ, 0 ≤ m → S m 0 = m) ∧ (∀ m : ℤ, 0 ≤ m → (∀ k : ℤ, 0 ≤ k → S m (k + 1) = S m k + 1))) (n : ℤ) (hH1 : 0 ≤ n) :
    S n 1 = n + 1 := by
  -- 1. D1
  have s1 : S n 1 = S n 0 + 1 := by have hyp := hD1.2 n hH1 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : S n 0 = n := by have hyp := hD1.1 n hH1; ring_nf at hyp ⊢; linarith
  -- 3. algebra, from 1, 2
  linear_combination s1 + s2

end Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.ARecursionWithAParameterOverTheNaturals
