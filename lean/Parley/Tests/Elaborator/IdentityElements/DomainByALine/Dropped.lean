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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/identity-elements/domain-by-a-line.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.DomainByALine.Dropped

theorem dropped (j : ℤ) (hH2 : 0 < j + 0) :
    j * (j + 1) = j * (j + 1) := by
  -- 1. D1, from H2
  exact rfl

end Parley.Tests.Elaborator.IdentityElements.DomainByALine.Dropped
