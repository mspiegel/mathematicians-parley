module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sums

/-! Written from tests/stdlib/sums.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sums.ARealSumAddOne

theorem a_real_sum_add_one {α : Type*} [Nonempty α] (X : Set α) (Y : Set α) (hH2 : Y ⊆ X) (hH3 : Y.Finite) (a : α) (hH4 : a ∈ X) (hH5 : ¬ a ∈ Y) (t : α → ℝ) (hH6 : Set.MapsTo t X (Set.univ : Set ℝ)) :
    (∑ᶠ x ∈ (Y ∪ ({a} : Set α)), (t x : ℝ)) = (∑ᶠ x ∈ Y, (t x : ℝ)) + t a := by
  -- 1. mun:sum-add-one, from H2, H3, H4, H5
  exact (Parley.Items.Stdlib.Sums.mun_sum_add_one (t := t) (X := X) (Y := Y) (a := a) hH2 hH3 hH4 hH5)

end Parley.Tests.Stdlib.Sums.ARealSumAddOne
