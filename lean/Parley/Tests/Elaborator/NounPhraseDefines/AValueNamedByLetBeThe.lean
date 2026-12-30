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
public import Mathlib.Tactic.Set
public import Parley.Items.Tests.Elaborator.NounPhraseDefines

/-! Written from tests/elaborator/noun-phrase-defines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.NounPhraseDefines.AValueNamedByLetBeThe

theorem a_value_named_by_let_be_the (x : ℝ) (y : ℝ) :
    2 * ((x + y) / 2) = x + y := by
  set! m : ℝ := (x + y) / 2 with hD3
  change 2 * m = x + y
  -- 1. D1 a := x, b := y
  have s1 : (x + y) / 2 = (x + y) / 2 := rfl
  -- 2. calculation
  calc 2 * m = 2 * ((x + y) / 2) := by simp (disch := omega) only [hD3]
    _ = 2 * ((x + y) / 2) := rfl
    _ = x + y := by ring1

end Parley.Tests.Elaborator.NounPhraseDefines.AValueNamedByLetBeThe
