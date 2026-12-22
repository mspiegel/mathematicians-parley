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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-substitution-into-a-line-claimed-turned-round.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASubstitutionIntoALineClaimedTurnedRound.ASubstitutionAtOnePlaceOfALine

theorem a_substitution_at_one_place_of_a_line (a : ℝ) (b : ℝ) (c : ℝ) (hH4 : b = 5) (hH5 : a + b = c + b) :
    a + b = c + 5 := by
  -- 1. substitute b = 5 (H4) into H5
  exact Eq.subst (motive := (fun t : ℝ => a + b = c + t)) hH4 hH5

end Parley.Tests.Elaborator.ASubstitutionIntoALineClaimedTurnedRound.ASubstitutionAtOnePlaceOfALine
