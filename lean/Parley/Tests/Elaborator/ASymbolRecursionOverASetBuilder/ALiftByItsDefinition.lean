module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder

/-! Written from tests/elaborator/a-symbol-recursion-over-a-set-builder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASymbolRecursionOverASetBuilder.ALiftByItsDefinition

theorem a_lift_by_its_definition (f : ℝ → ℝ) :
    LeanBridges.Functions.SameFunction (fun c : ℝ => f c + 1) (fun c : ℝ => f c + 1) {c : ℝ | c > 0} {c : ℝ | c > 0} := by
  -- 1. D1
  exact LeanBridges.Functions.SameFunction.refl (fun c : ℝ => f c + 1) {c : ℝ | c > 0}

end Parley.Tests.Elaborator.ASymbolRecursionOverASetBuilder.ALiftByItsDefinition
