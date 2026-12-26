module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from tests/elaborator/an-equation-an-obtain-lays-down-in-an-and.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.AnEquationAnObtainLaysDownInAnAnd

theorem def_climbs (g : ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) :
    h 0 = 0 ∧ (∀ u : ℝ, h u ≤ g u * x) ↔ h 0 = 0 ∧ (∀ u : ℝ, h u ≤ g u * x) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.AnEquationAnObtainLaysDownInAnAnd
