module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Parley.Items.Tests.Elaborator.SymbolRecursion

/-! Written from tests/elaborator/symbol-recursion.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.SymbolRecursion.TheSymbolAtZero

theorem the_symbol_at_zero (f : ℝ → ℝ) :
    (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (0 : ℤ)) = f := by
  -- 1. D1
  exact Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift_rule_1 f

end Parley.Tests.Elaborator.SymbolRecursion.TheSymbolAtZero
