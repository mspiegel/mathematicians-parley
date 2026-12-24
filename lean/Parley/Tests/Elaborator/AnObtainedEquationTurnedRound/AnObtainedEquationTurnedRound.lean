module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Tests.Elaborator.AnObtainedEquationTurnedRound.TwoFunctionsAgreeSomewhere

/-! Written from tests/elaborator/an-obtained-equation-turned-round.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnObtainedEquationTurnedRound.AnObtainedEquationTurnedRound

theorem an_obtained_equation_turned_round (p : ℝ → ℝ) (q : ℝ → ℝ) (hH3 : p 3 = 0) (hH4 : q 3 = 0) :
    (∃ s : ℝ, q s = p s) := by
  -- 1. obtain s: lem:two-functions-agree-somewhere u := 3, from H1, H2, H3, H4
  obtain ⟨s, s1⟩ := (Parley.Tests.Elaborator.AnObtainedEquationTurnedRound.TwoFunctionsAgreeSomewhere.two_functions_agree_somewhere (f := q) (g := p) (u := (3 : ℝ)) hH4 hH3)
  -- 2. exhibit, from 1
  exact ⟨s, s1⟩

end Parley.Tests.Elaborator.AnObtainedEquationTurnedRound.AnObtainedEquationTurnedRound
