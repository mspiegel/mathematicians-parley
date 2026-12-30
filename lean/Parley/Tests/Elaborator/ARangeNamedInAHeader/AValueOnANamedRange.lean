module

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

/-! Written from tests/elaborator/a-range-named-in-a-header.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARangeNamedInAHeader.AValueOnANamedRange

theorem a_value_on_a_named_range (h : ℤ) (hH1 : 0 < h) (v : ℤ → ℤ) (hD2 : ∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) h → v x = 5 * x - 7) (a : ℤ) (hH2 : a ∈ Finset.Icc (1 : ℤ) h) :
    v a = 5 * a - 7 := by
  set! X : Set ℤ := (Set.Icc (1 : ℤ) h : Set ℤ) with hD1
  have hD1_finite : X.Finite := by rw [hD1]; exact Set.finite_Icc _ _
  -- 1. D2, from H2
  simp (disch := omega) only [hD2 _ hH2]

end Parley.Tests.Elaborator.ARangeNamedInAHeader.AValueOnANamedRange
