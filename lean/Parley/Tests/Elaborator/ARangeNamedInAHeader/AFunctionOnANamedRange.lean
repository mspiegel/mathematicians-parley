module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-range-named-in-a-header.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARangeNamedInAHeader.AFunctionOnANamedRange

theorem a_function_on_a_named_range (h : ℤ) (hH1 : 0 < h) (v : ℤ → ℤ) (hD2 : ∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) h → v x = 5 * x - 7) :
    {a ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | v a < 0} ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) := by
  set! X : Set ℤ := (Set.Icc (1 : ℤ) h : Set ℤ) with hD1
  have hD1_finite : X.Finite := by rw [hD1]; exact Set.finite_Icc _ _
  set! L : Set ℤ := {z ∈ X | v z < 0} with hD3
  have hD3_finite : L.Finite := by rw [hD3]; exact (hD1_finite).subset (fun _ hyp => hyp.1)
  change L ⊆ X
  -- 1. mun:set-builder-subset, from D3
  exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ => v z < 0)) (X := X))

end Parley.Tests.Elaborator.ARangeNamedInAHeader.AFunctionOnANamedRange
