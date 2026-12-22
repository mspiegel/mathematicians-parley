module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/identity-elements/value-in-a-chain-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.ValueInAChainTurned.Dropped

theorem dropped (a : ℝ) (b : ℝ) (x : ℝ) (hH3 : x ∈ (Set.Icc a b : Set ℝ)) (z : ℝ) (h : ℝ → ℝ) (hD1 : ∀ y : ℝ, y ∈ (Set.Icc a b : Set ℝ) → h y = 2 * y + 0) (hH5 : z < 2 * x) (hH6 : h x ≤ 1) :
    z < 1 := by
  -- 1. transitivity, from H5, D1, H6
  have r12_1 : x ∈ (Set.Icc a b : Set ℝ) := by exact hH3
  exact lt_of_lt_of_le (LT.lt.trans_eq hH5 (show 2 * x = h x by simpa only [add_zero] using (hD1 _ r12_1).symm)) hH6

end Parley.Tests.Elaborator.IdentityElements.ValueInAChainTurned.Dropped
