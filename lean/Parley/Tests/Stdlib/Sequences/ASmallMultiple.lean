module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Parley.Stdlib.Sequences.BoundedTimesSmall

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.ASmallMultiple

theorem a_small_multiple (y : ℝ) (r : ℝ) (hH3 : abs r < 3) (hH4 : abs y < 1 / 3) :
    abs (r * y) < 3 * (1 / 3) := by
  -- 1. mun:bounded-times-small C := r, u := y, K := 3, d := 1/3, from H3, H4
  exact (Parley.Stdlib.Sequences.BoundedTimesSmall.bounded_times_small (C := r) (u := y) (K := (3 : ℝ)) (d := (1 / 3 : ℝ)) (by norm_num) hH3 hH4)

end Parley.Tests.Stdlib.Sequences.ASmallMultiple
