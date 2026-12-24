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
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/e-as-an-argument.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.EAsAnArgument.EBoundByAFunctionsRule

theorem e_bound_by_a_functions_rule :
    2 + 1 = 3 := by
  -- 1. algebra
  ring1

end Parley.Tests.Elaborator.EAsAnArgument.EBoundByAFunctionsRule
