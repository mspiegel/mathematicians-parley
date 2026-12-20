module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity.Basic

/-! Written from tests/elaborator/symbol-defines.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.SymbolDefines

theorem def_difference (f : ℂ → ℂ) :
    (fun x : ℝ => f ((x : ℂ) + 1) - f (x : ℂ)) = (fun x : ℝ => f ((x : ℂ) + 1) - f (x : ℂ)) :=
  rfl

theorem def_shift (f : ℂ → ℂ) (h : ℂ) :
    (fun x : ℝ => f ((x : ℂ) + h)) = (fun x : ℝ => f ((x : ℂ) + h)) :=
  rfl

end Parley.Items.Tests.Elaborator.SymbolDefines
