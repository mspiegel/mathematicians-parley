module

public import Functions
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.CoeSort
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

namespace Parley.Tests.Notations.Permutations.ASignOfAPermutation

theorem a_sign_of_a_permutation (m : ℤ) (hH1 : 0 < m) (σ : ↥((Set.Icc (1 : ℤ) m : Set ℤ)) → ℤ) (hH2 : σ ∈ LeanBridges.Functions.permutations (Set.Icc (1 : ℤ) m : Set ℤ)) (hH3 : LeanBridges.Functions.sgn σ = 1) :
    LeanBridges.Functions.sgn σ + 1 = 2 := by
  -- 1. algebra, from H3
  linear_combination hH3

end Parley.Tests.Notations.Permutations.ASignOfAPermutation
