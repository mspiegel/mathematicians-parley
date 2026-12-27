module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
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

namespace Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionOverTheNaturals

theorem a_recursion_over_the_naturals (H : ℤ → ℚ) (hD1 : H 1 = (1 : ℚ) ∧ (∀ k : ℤ, 0 < k → H (k + 1) = H k + 1 / ((k : ℚ) + 1))) :
    H 2 = 3 / 2 := by
  -- 1. D1
  have s1 : H (1 + 1) = H 1 + 1 / (1 + 1) := by have hyp := hD1.2 (1 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : H 1 = 1 := by have hyp := hD1.1; ring_nf at hyp ⊢; linarith
  -- 3. calculation
  have s3 : H 2 = H 1 + 1 / (1 + 1) := by
    calc H 2 = H (1 + 1) := by norm_num
      _ = H 1 + 1 / (1 + 1) := s1
  -- 4. algebra, from 2, 3
  linear_combination ((2) / (((2 : ℚ)))) * s2 + ((4) / (((2 : ℚ)) * ((2 : ℚ)))) * s3

end Parley.Tests.Elaborator.RecursionsOfSeveralArguments.ARecursionOverTheNaturals
