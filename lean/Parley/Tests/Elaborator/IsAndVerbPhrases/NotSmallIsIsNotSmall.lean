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

namespace Parley.Tests.Elaborator.IsAndVerbPhrases.NotSmallIsIsNotSmall

theorem not_small_is_is_not_small (x : ℝ) (hH2 : ¬ (-1 < x ∧ x < 1)) :
    ¬ (-1 < x ∧ x < 1) := by
  -- 1. restate H2
  exact hH2

end Parley.Tests.Elaborator.IsAndVerbPhrases.NotSmallIsIsNotSmall
