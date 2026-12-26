module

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
public import Parley.Items.Tests.Elaborator.IsAndVerbPhrases

/-! Written from tests/elaborator/is-and-verb-phrases.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IsAndVerbPhrases.ALargerNumberExceeds

theorem a_larger_number_exceeds (a : ℝ) (b : ℝ) (hH3 : b < a) :
    b < a := by
  -- 1. D2 x := a, y := b, from H3
  exact hH3

end Parley.Tests.Elaborator.IsAndVerbPhrases.ALargerNumberExceeds
