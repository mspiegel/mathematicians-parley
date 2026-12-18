module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/is-and-verb-phrases.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.IsAndVerbPhrases

theorem def_small {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) :
    -1 < x ∧ x < 1 ↔ -1 < x ∧ x < 1 :=
  Iff.rfl

theorem def_exceeds {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) (y : K) :
    y < x ↔ y < x :=
  Iff.rfl

theorem def_reaches {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K] [IsStrictOrderedRing K] (d : K) (x : K) (y : K) :
    x - y < d ∧ y - x < d ↔ x - y < d ∧ y - x < d :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.IsAndVerbPhrases
