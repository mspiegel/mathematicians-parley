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
public import Parley.Tests.Elaborator.AMapNamingAnItemsLetter.AMapOfOneValueIsReal

/-! Written from tests/elaborator/a-map-naming-an-items-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapNamingAnItemsLetter.AMapOfOneValueCitedWithoutTheValue

theorem a_map_of_one_value_cited_without_the_value (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (C : ℝ) :
    (∀ x ∈ D, True) := by
  -- 1. thm:a-map-of-one-value-is-real, from H1
  exact (Parley.Tests.Elaborator.AMapNamingAnItemsLetter.AMapOfOneValueIsReal.a_map_of_one_value_is_real (D := D) hH1 (C := C))

end Parley.Tests.Elaborator.AMapNamingAnItemsLetter.AMapOfOneValueCitedWithoutTheValue
