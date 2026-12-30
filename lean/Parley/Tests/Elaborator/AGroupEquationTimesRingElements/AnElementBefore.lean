module

public import GroupRings
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.ZMod.Defs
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
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-group-equation-times-ring-elements.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AGroupEquationTimesRingElements.AnElementBefore

theorem an_element_before {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) (y : G) (hH3 : y ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH4 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hA1 : x = y) :
    u * LeanBridges.GroupRings.element x = u * LeanBridges.GroupRings.element y := by
  -- 1. ring algebra, from A1
  exact LeanBridges.GroupRings.used_once u 1 (congrArg (LeanBridges.GroupRings.element) hA1) (by ring_words [])

end Parley.Tests.Elaborator.AGroupEquationTimesRingElements.AnElementBefore
