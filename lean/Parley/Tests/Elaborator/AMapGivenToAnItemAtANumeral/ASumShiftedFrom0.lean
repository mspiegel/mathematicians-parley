module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-map-given-to-an-item-at-a-numeral.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapGivenToAnItemAtANumeral.ASumShiftedFrom0

theorem a_sum_shifted_from_0 (b : ℤ) (hH1 : 0 ≤ b) (t : ℤ → ℝ) :
    (∑ j ∈ Finset.Icc (1 : ℤ) (b + 1), (-1 * t (j - 1) : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) b, (-1 * t j : ℝ)) := by
  -- 1. mun:sum-shift c := 1, t := (j ∈ {0, …, b} ↦ (−1)·t(j))
  have hI : (∑ k ∈ Finset.Icc (0 : ℤ) b, (-1 * t k : ℝ)) = (∑ k ∈ Finset.Icc (0 + 1 : ℤ) (b + 1), (-1 * t (k - 1) : ℝ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_shift (t := (fun j : ℤ => -1 * t j)) (a := (0 : ℤ)) (b := b) (c := (1 : ℤ))))
  simpa only [zero_add, Int.cast_zero, Int.cast_one] using hI.symm

end Parley.Tests.Elaborator.AMapGivenToAnItemAtANumeral.ASumShiftedFrom0
