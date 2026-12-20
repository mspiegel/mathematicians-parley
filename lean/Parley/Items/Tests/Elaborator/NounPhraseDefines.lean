module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from tests/elaborator/noun-phrase-defines.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.NounPhraseDefines

theorem def_average {K : Type*} [Field K] (a : K) (b : K) :
    (a + b) / 2 = (a + b) / 2 :=
  rfl

theorem def_shift (f : ℂ → ℂ) (h : ℂ) :
    (fun x : ℝ => f ((x : ℂ) + h)) = (fun x : ℝ => f ((x : ℂ) + h)) :=
  rfl

end Parley.Items.Tests.Elaborator.NounPhraseDefines
