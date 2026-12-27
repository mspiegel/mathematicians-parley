module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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

namespace Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionNested

theorem a_recursion_nested (A : ℤ → ℤ → ℤ) (hD1 : (∀ n : ℤ, 0 ≤ n → A 0 n = n + 1) ∧ (∀ m : ℤ, 0 ≤ m → A (m + 1) 0 = A m 1) ∧ (∀ m : ℤ, 0 ≤ m → (∀ n : ℤ, 0 ≤ n → A (m + 1) (n + 1) = A m (A (m + 1) n)))) :
    A 1 0 = 2 := by
  -- 1. D1
  have s1 : A (0 + 1) 0 = A 0 1 := by have hyp := hD1.2.1 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : A 0 1 = 1 + 1 := by have hyp := hD1.1 (1 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 3. calculation
  calc A 1 0 = A (0 + 1) 0 := by norm_num
    _ = A 0 1 := s1
    _ = 1 + 1 := s2
    _ = 2 := by norm_num

end Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionNested
