module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/identity-elements/inspected-prime.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.InspectedPrime.Dropped

theorem dropped (m : ℤ) (hH1 : 0 < m) (hH2 : m + 0 = 97) :
    Nat.Prime m.toNat := by
  -- 1. inspection, from H2
  norm_num [(show m = 97 by simpa only [add_zero] using hH2)]

end Parley.Tests.Elaborator.IdentityElements.InspectedPrime.Dropped
