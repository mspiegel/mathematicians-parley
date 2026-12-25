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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/letters-the-page-chose.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.LettersThePageChose.ASubstitutionAmongManyLetters

theorem a_substitution_among_many_letters (q : ℝ) (r : ℝ) (s : ℝ) (t : ℝ) (u : ℝ) (v : ℝ) (w : ℝ) (z : ℝ) (hH9 : q + r + s + t = u + v) (hH10 : w * (u + v) < z) :
    w * (q + r + s + t) < z := by
  -- 1. substitute q + r + s + t = u + v (H9) into H10
  exact Eq.subst (motive := (fun t1 : ℝ => w * t1 < z)) hH9.symm hH10

end Parley.Tests.Elaborator.LettersThePageChose.ASubstitutionAmongManyLetters
