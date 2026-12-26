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

/-! Written from tests/elaborator/is-and-verb-phrases.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IsAndVerbPhrases.DoesNotExceedIsNotExceeds

theorem does_not_exceed_is_not_exceeds (x : ℝ) (y : ℝ) (hH3 : ¬ y < x) :
    ¬ y < x := by
  -- 1. restate H3
  exact hH3

end Parley.Tests.Elaborator.IsAndVerbPhrases.DoesNotExceedIsNotExceeds
