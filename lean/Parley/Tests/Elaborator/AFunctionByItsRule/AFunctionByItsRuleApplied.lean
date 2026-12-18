module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-function-by-its-rule.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionByItsRule.AFunctionByItsRuleApplied

theorem a_function_by_its_rule_applied (y : ℝ) (hH2 : (fun x : ℝ => 2 * x) y = 4) :
    2 * y = 4 := by
  -- 1. restate H2
  exact hH2

end Parley.Tests.Elaborator.AFunctionByItsRule.AFunctionByItsRuleApplied
