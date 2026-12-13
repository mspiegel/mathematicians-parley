module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from tests/notations/sums.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Sums.AProductOverARangeSplitAtItsLast

theorem a_product_over_a_range_split_at_its_last (n : ℤ) (hH1 : 0 < n) (t : ℤ → ℝ) :
    (∏ k ∈ Finset.Icc (1 : ℤ) (n + 1), (t k : ℝ)) = (∏ k ∈ Finset.Icc (1 : ℤ) n, (t k : ℝ)) * t (n + 1) := by
  -- 1. mun:product-extended-set a := 1
  have r107_1 : n ≥ 1 := by exact hH1
  exact (Parley.Items.Stdlib.Sums.mun_product_extended_set (t := t) (a := (1 : ℤ)) (n := n) r107_1)

end Parley.Tests.Notations.Sums.AProductOverARangeSplitAtItsLast
