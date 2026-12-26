module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from tests/elaborator/symbol-defines.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.SymbolDefines

theorem def_difference (f : ℝ → ℝ) :
    (fun x : ℝ => f (x + 1) - f x) = (fun x : ℝ => f (x + 1) - f x) :=
  by rfl

theorem def_shift (f : ℝ → ℝ) (h : ℝ) :
    (fun x : ℝ => f (x + h)) = (fun x : ℝ => f (x + h)) :=
  by rfl

end Parley.Items.Tests.Elaborator.SymbolDefines
