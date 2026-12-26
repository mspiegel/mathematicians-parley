module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-map-given-to-an-item-at-a-numeral.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapGivenToAnItemAtANumeral.ASumOfOneTermAProduct

theorem a_sum_of_one_term_a_product (m : ℤ) (hH1 : 0 ≤ m) :
    (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat * (m + (0 - j)) : ℤ)) = (-1) ^ 0 * (m + (0 - 0)) := by
  -- 1. mun:sum-single t := (j ∈ {0, …, 0} ↦ (−1)ʲ·(m + (0 − j)))
  refine (show (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat * (m + (0 - j)) : ℤ)) = (-1) ^ 0 * (m + (0 - 0)) ↔ (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat * (m + (0 - j)) : ℤ)) = (-1) ^ 0 * m by simp only [sub_zero, add_zero]).mpr ?_
  have hI : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ k.toNat * (m + (0 - k)) : ℤ)) = (-1) ^ 0 * (m + (0 - 0)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun j : ℤ => (-1) ^ j.toNat * (m + (0 - j)))) (a := (0 : ℤ))))
  simpa only [sub_zero, add_zero, Int.cast_zero] using hI

end Parley.Tests.Elaborator.AMapGivenToAnItemAtANumeral.ASumOfOneTermAProduct
