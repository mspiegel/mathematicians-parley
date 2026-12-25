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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from corpus/stdlib/numbers.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Numbers.AbsDifferenceSwap

theorem abs_difference_swap (x : ℝ) (y : ℝ) :
    abs (x - y) = abs (y - x) := by
  -- 1. algebra
  have s1 : x - y = -(y - x) := by ring1
  -- 2. calculation
  calc abs (x - y) = abs (-(y - x)) := congrArg (fun t : ℝ => abs t) s1
    _ = abs (y - x) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := y - x))

end Parley.Stdlib.Numbers.AbsDifferenceSwap
