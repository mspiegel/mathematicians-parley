module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/identity-elements/arithmetic-link.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.ArithmeticLink.Dropped

theorem dropped (j : ℤ) (y : ℤ) (hH3 : y = j + 0 + (1 + 1)) :
    y = j + 2 := by
  -- 1. calculation
  calc y = j + 0 + (1 + 1) := hH3
    _ = j + 2 := by norm_num

end Parley.Tests.Elaborator.IdentityElements.ArithmeticLink.Dropped
