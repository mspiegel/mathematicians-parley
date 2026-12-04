module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/reading-block-letters.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ReadingBlockLetters.AForAllLineInARequiresLineByAMethod

theorem a_for_all_line_in_a_requires_line_by_a_method (hH1 : ∀ x : ℝ, x ^ 2 + 1 > 0) :
    True := by
  -- 1. proof
  have r25_1 : ∀ y : ℝ, y ^ 2 + 1 > 0 := by exact hH1
  -- what this block shows, Lean's types give
  exact trivial

end Parley.Tests.Elaborator.ReadingBlockLetters.AForAllLineInARequiresLineByAMethod
