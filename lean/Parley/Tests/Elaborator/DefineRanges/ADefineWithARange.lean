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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Tests.Elaborator.DefineRanges

/-! Written from tests/elaborator/define-ranges.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.DefineRanges.ADefineWithARange

theorem a_define_with_a_range (x : ℝ) (y : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → abs (x - y) < ε) :
    (∀ ε : ℝ, ε > 0 → abs (x - y) < ε) := by
  -- 1. D1, from H3
  exact hH3

end Parley.Tests.Elaborator.DefineRanges.ADefineWithARange
