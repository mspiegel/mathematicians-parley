module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Limits.BoundedTimesSmall

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.ASmallProduct

theorem a_small_product (y : ℝ) (z : ℝ) (hH3 : abs y < 2) (hH4 : abs z < 3) :
    abs (y * z) < 2 * 3 := by
  -- 1. mun:bounded-times-small C := y, u := z, K := 2, d := 3, from H3, H4
  exact (Parley.Stdlib.Limits.BoundedTimesSmall.bounded_times_small (C := y) (u := z) (K := (2 : ℝ)) (d := (3 : ℝ)) (by norm_num) hH3 hH4)

end Parley.Tests.Stdlib.Limits.ASmallProduct
