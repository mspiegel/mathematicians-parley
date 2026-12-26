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
public import Parley.Items.Tests.Elaborator.NounPhraseDefines

/-! Written from tests/elaborator/noun-phrase-defines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.NounPhraseDefines.AFunctionNamedInWords

theorem a_function_named_in_words (f : ℝ → ℝ) (h : ℝ) :
    (fun x : ℝ => f (x + h)) = (fun x : ℝ => f (x + h)) := by
  -- 1. D2
  exact rfl

end Parley.Tests.Elaborator.NounPhraseDefines.AFunctionNamedInWords
