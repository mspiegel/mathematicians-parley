module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Logarithms

/-! Written from tests/stdlib/logarithms.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Logarithms.TheLineBelowExp

theorem the_line_below_exp (y : ℝ) :
    1 + (y - 3) ≤ Real.exp (y - 3) := by
  -- 1. thm:one-plus-at-most-exp x := y − 3
  exact (Parley.Items.Stdlib.Logarithms.thm_one_plus_at_most_exp (x := y - 3))

end Parley.Tests.Stdlib.Logarithms.TheLineBelowExp
