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
public import Parley.Stdlib.Continuity.AbsProductLt

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.ASmallTimesABounded

theorem a_small_times_a_bounded (y : ℝ) (z : ℝ) (hH3 : abs y < 3) (hH4 : abs z < 2) :
    abs (y * z) < 3 * 2 := by
  -- 1. mun:abs-product-lt C := y, u := z, K := 3, d := 2, from H3, H4
  exact (Parley.Stdlib.Continuity.AbsProductLt.abs_product_lt (C := y) (u := z) (K := (3 : ℝ)) (d := (2 : ℝ)) (by norm_num) hH3 hH4)

end Parley.Tests.Stdlib.Continuity.ASmallTimesABounded
