module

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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions

/-! Written from tests/stdlib/functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Functions.FunctionByRuleDomain

theorem function_by_rule_domain {α : Type*} [Nonempty α] (A : Set α) (E : α → α) :
    A = A := by
  -- 1. mun:functions-function-by-rule-domain, from H2
  exact (Parley.Items.Stdlib.Functions.mun_function_by_rule_domain (A := A) (E := E))

end Parley.Tests.Stdlib.Functions.FunctionByRuleDomain
