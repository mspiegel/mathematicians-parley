module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.NormNum.Basic

/-! Written from tests/elaborator/a-symbol-define-read-at-a-point.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.ASymbolDefineReadAtAPoint

theorem def_halved (f : ℝ → ℝ) :
    LeanBridges.Functions.SameFunction (fun x : ℝ => f x / 2) (fun x : ℝ => f x / 2) {x : ℝ | x > 0} {x : ℝ | x > 0} :=
  by rfl

end Parley.Items.Tests.Elaborator.ASymbolDefineReadAtAPoint
