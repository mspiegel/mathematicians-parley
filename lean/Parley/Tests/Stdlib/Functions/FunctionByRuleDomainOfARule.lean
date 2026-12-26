module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Parley.Items.Stdlib.Functions

/-! Written from tests/stdlib/functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Functions.FunctionByRuleDomainOfARule

theorem function_by_rule_domain_of_a_rule :
    {t : ℝ | t > 0} = {t : ℝ | t > 0} := by
  -- 1. mun:functions-function-by-rule-domain E := (the map sending c ∈ {t ∈ ℝ : t > 0} to c + 1)
  exact (Parley.Items.Stdlib.Functions.mun_function_by_rule_domain (A := {t : ℝ | t > 0}) (E := (fun c : ℝ => c + 1)))

end Parley.Tests.Stdlib.Functions.FunctionByRuleDomainOfARule
