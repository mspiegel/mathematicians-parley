module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/identity-elements/power-by-an-equation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.PowerByAnEquation.Dropped

theorem dropped (x : ℝ) (y : ℝ) (hH3 : (2 : ℝ) ^ (x * y + 0) = 3) :
    (2 : ℝ) ^ (x * y) * 2 = 6 := by
  -- 1. algebra, from H3
  linear_combination (norm := ring_nf) (2) * hH3

end Parley.Tests.Elaborator.IdentityElements.PowerByAnEquation.Dropped
