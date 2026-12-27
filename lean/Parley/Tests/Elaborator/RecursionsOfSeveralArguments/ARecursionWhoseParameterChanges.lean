module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/recursions-of-several-arguments.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionWhoseParameterChanges

theorem a_recursion_whose_parameter_changes (Q : ℝ → ℤ → ℝ) (hD1 : (∀ x : ℝ, Q x 0 = x) ∧ (∀ x : ℝ, ∀ k : ℤ, 0 ≤ k → Q x (k + 1) = Q (x ^ 2) k)) (y : ℝ) :
    Q y 1 = y ^ 2 := by
  -- 1. D1
  have s1 : Q y 1 = Q (y ^ 2) 0 := by have hyp := hD1.2 y (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : Q (y ^ 2) 0 = y ^ 2 := by have hyp := hD1.1 (y ^ 2); ring_nf at hyp ⊢; linarith
  -- 3. calculation
  calc Q y 1 = Q (y ^ 2) 0 := s1
    _ = y ^ 2 := s2

end Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionWhoseParameterChanges
