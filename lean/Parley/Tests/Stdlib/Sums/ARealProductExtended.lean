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

/-! Written from tests/stdlib/sums.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sums.ARealProductExtended

theorem a_real_product_extended (a : ℤ) (n : ℤ) (hH3 : a ≤ n + 1) (t : ℤ → ℝ) :
    (∏ k ∈ Finset.Icc a (n + 1), (t k : ℝ)) = (∏ k ∈ Finset.Icc a n, (t k : ℝ)) * t (n + 1) := by
  -- 1. mun:product-extended, from H3
  exact (Parley.Items.Stdlib.Sums.mun_product_extended (t := t) (a := a) (n := n) hH3)

end Parley.Tests.Stdlib.Sums.ARealProductExtended
