module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-sum-of-naturals-for-all.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASumOfNaturalsForAll.ASumOfNaturalsForAll

theorem a_sum_of_naturals_for_all (k : ℤ) (hH1 : 0 < k) :
    (∀ n : ℤ, 0 < n → n + k ≥ 1) := by
  -- 1. membership
  have s1 : ∀ n : ℤ, 0 < n → 0 < n + k := by intro n h_n; exact add_pos (h_n) (hH1)
  -- 2. proof
  intro n hK1
  -- 2.1. instantiate n := n in line 1
  have s2_1 : 0 < n + k := by exact (s1 n hK1)
  -- 2.2. inequalities, from 2.1
  linarith only [s2_1]

end Parley.Tests.Elaborator.ASumOfNaturalsForAll.ASumOfNaturalsForAll
