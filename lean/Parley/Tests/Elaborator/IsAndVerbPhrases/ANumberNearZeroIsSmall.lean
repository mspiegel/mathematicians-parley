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

namespace Parley.Tests.Elaborator.IsAndVerbPhrases.ANumberNearZeroIsSmall

theorem a_number_near_zero_is_small (a : ℝ) (hH2 : -1 < a ∧ a < 1) :
    (-1 < a ∧ a < 1) := by
  -- 1. D1 x := a, from H2
  exact ⟨hH2.1, hH2.2⟩

end Parley.Tests.Elaborator.IsAndVerbPhrases.ANumberNearZeroIsSmall
