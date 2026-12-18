module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SProd
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/identity-elements/value-by-an-equation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.ValueByAnEquation.Dropped

theorem dropped (A : Set ℂ) (C : Set ℂ) (B : ℂ × ℂ → ℂ) (hH3 : Set.MapsTo B (A ×ˢ A) C) (hH4 : B ((0 : ℂ), (0 + 1 : ℂ)) = 0) :
    B ((0 : ℂ), (1 : ℂ)) + 1 = 1 := by
  -- 1. algebra, from H4
  linear_combination (norm := ring_nf) hH4

end Parley.Tests.Elaborator.IdentityElements.ValueByAnEquation.Dropped
