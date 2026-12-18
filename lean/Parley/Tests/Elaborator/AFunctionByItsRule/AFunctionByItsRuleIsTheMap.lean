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

namespace Parley.Tests.Elaborator.AFunctionByItsRule.AFunctionByItsRuleIsTheMap

theorem a_function_by_its_rule_is_the_map (y : ℝ) (hH2 : (fun x : ℝ => x + 1) y = 3) :
    (fun x : ℝ => x + 1) y = 3 := by
  -- 1. restate H2
  exact hH2

end Parley.Tests.Elaborator.AFunctionByItsRule.AFunctionByItsRuleIsTheMap
