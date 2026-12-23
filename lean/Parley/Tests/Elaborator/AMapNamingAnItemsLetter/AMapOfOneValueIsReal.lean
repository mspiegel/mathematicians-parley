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

/-! Written from tests/elaborator/a-map-naming-an-items-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapNamingAnItemsLetter.AMapOfOneValueIsReal

theorem a_map_of_one_value_is_real (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (C : ℝ) :
    (∀ x ∈ D, True) := by
  -- 1. membership
  intro x h_x; exact by trivial

end Parley.Tests.Elaborator.AMapNamingAnItemsLetter.AMapOfOneValueIsReal
