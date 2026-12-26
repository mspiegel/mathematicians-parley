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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-phrase-of-two-parts-as-one-condition.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseOfTwoPartsAsOneCondition.BesideAnotherCondition

theorem beside_another_condition (u : ℝ) (hH2 : ∀ s : ℝ, (0 ≤ s ∧ s ≤ u) ∧ s ≠ 1 → s * s < 3) (r : ℝ) (hH4 : 0 ≤ r ∧ r ≤ u) (hH5 : r ≠ 1) :
    r * r < 3 := by
  -- 1. instantiate s := r in H2, from H4, H5
  exact (hH2 r ⟨hH4, hH5⟩)

end Parley.Tests.Elaborator.APhraseOfTwoPartsAsOneCondition.BesideAnotherCondition
