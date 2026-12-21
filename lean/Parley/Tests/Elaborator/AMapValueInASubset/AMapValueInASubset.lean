module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-map-value-in-a-subset.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapValueInASubset.AMapValueInASubset

theorem a_map_value_in_a_subset (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) :
    (∀ x ∈ D, True) := by
  -- 1. mun:in-subset, from H1
  intro x h_x; (trivial)

end Parley.Tests.Elaborator.AMapValueInASubset.AMapValueInASubset
