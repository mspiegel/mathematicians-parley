module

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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/citing-under-a-binder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CitingUnderABinder.ConstantPlusValues

theorem constant_plus_values (p : ℤ) (f : ℤ → ℤ) :
    (∀ n : ℤ, p + f n = f n + p) := by
  -- 1. proof
  intro n
  -- 1.1. mun:function-value
  -- 1.2. algebra, from 1.1
  ring1

end Parley.Tests.Elaborator.CitingUnderABinder.ConstantPlusValues
