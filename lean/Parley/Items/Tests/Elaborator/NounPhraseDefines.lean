module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/noun-phrase-defines.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.NounPhraseDefines

theorem def_average {K : Type*} [Field K] [CharZero K] (a : K) (b : K) :
    (a + b) / 2 = (a + b) / 2 :=
  by rfl

theorem def_shift (f : ℝ → ℝ) (h : ℝ) :
    (fun x : ℝ => f (x + h)) = (fun x : ℝ => f (x + h)) :=
  by rfl

end Parley.Items.Tests.Elaborator.NounPhraseDefines
