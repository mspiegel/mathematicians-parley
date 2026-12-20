module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Tests.Elaborator.NounPhraseDefines

/-! Written from tests/elaborator/noun-phrase-defines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.NounPhraseDefines.TheAverageOfTwoEqualNumbers

theorem the_average_of_two_equal_numbers (x : ℝ) :
    (x + x) / 2 = x := by
  -- 1. D1 a := x, b := x
  have s1 : (x + x) / 2 = (x + x) / 2 := rfl
  -- 2. calculation
  calc (x + x) / 2 = (x + x) / 2 := rfl
    _ = x := by ring1

end Parley.Tests.Elaborator.NounPhraseDefines.TheAverageOfTwoEqualNumbers
