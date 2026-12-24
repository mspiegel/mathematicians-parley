module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/an-obtained-equation-turned-round.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnObtainedEquationTurnedRound.TwoFunctionsAgreeSomewhere

lemma two_functions_agree_somewhere (f : ℝ → ℝ) (g : ℝ → ℝ) (u : ℝ) (hH4 : f u = 0) (hH5 : g u = 0) :
    (∃ t : ℝ, f t = g t) := by
  -- 1. transitivity, from H4, H5
  have s1 : f u = g u := by exact Eq.trans hH4 hH5.symm
  -- 2. exhibit, from 1
  exact ⟨u, s1⟩

end Parley.Tests.Elaborator.AnObtainedEquationTurnedRound.TwoFunctionsAgreeSomewhere
