module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/identity-elements/cases-sides-squared.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.CasesSidesSquared.Control

theorem control (x : ℝ) (hH2 : x ^ 2 = 1 ∨ x ^ 2 = 4) :
    x ^ 2 ≥ x ^ 2 := by
  -- 1. cases, from H2
  rcases hH2 with hC1 | hC2
  · skip
    -- 1.1. inequalities
    linarith
  · skip
    -- 1.2. inequalities
    linarith

end Parley.Tests.Elaborator.IdentityElements.CasesSidesSquared.Control
