module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from tests/elaborator/noun-phrase-defines.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.NounPhraseDefines

theorem def_average (a : ℝ) (b : ℝ) :
    (a + b) / 2 = (a + b) / 2 :=
  by rfl

theorem def_shift (f : ℝ → ℝ) (h : ℝ) :
    (fun x : ℝ => f (x + h)) = (fun x : ℝ => f (x + h)) :=
  by rfl

end Parley.Items.Tests.Elaborator.NounPhraseDefines
