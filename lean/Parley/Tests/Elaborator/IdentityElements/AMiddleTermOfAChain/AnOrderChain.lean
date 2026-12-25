module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/identity-elements/a-middle-term-of-a-chain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.AMiddleTermOfAChain.AnOrderChain

theorem an_order_chain (a : ℝ) (b : ℝ) (c : ℝ) (hH4 : a ≤ b / 1) (hH5 : b < c) :
    a < c := by
  -- 1. transitivity, from H4, H5
  linarith only [hH4, hH5]

end Parley.Tests.Elaborator.IdentityElements.AMiddleTermOfAChain.AnOrderChain
