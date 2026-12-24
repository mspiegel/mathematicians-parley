module

public import Functions
public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/notations/permutations.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Permutations.ASumOverThePermutations

theorem a_sum_over_the_permutations (m : ℤ) (hH1 : 0 < m) (c : ℤ → ℂ) (hH3 : (∑ᶠ τ ∈ (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)), ((LeanBridges.Functions.sgn (Set.Icc (1 : ℤ) m : Set ℤ) τ : ℂ) * c (τ 1) : ℂ)) = 0) :
    2 * (∑ᶠ τ ∈ (LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)), ((LeanBridges.Functions.sgn (Set.Icc (1 : ℤ) m : Set ℤ) τ : ℂ) * c (τ 1) : ℂ)) = 0 := by
  -- 1. algebra, from H3
  linear_combination (2) * hH3

end Parley.Tests.Notations.Permutations.ASumOverThePermutations
