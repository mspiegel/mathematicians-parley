module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/define-ranges.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.DefineRanges

theorem def_arbitrarily_near {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K] [IsStrictOrderedRing K] [CharZero K] (x : K) (y : K) :
    (∀ ε : K, ε > 0 → abs (x - y) < ε) ↔ (∀ ε : K, ε > 0 → abs (x - y) < ε) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.DefineRanges
