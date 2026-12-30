module

public import GroupRings
public import Groups
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/ring-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RingAlgebra.AnElementTurnedIntoItsInverse

theorem an_element_turned_into_its_inverse {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (x : G) (hH3 : x ∈ (Set.univ : Set G)) (y : G) (hH4 : y ∈ (Set.univ : Set G)) (z : G) (hH5 : z ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH6 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hA1 : a * x = x * a) (hA2 : a * y = y⁻¹ * a) (hA3 : a * z = z⁻¹ * a) :
    LeanBridges.GroupRings.element a * (LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y⁻¹ * z) + LeanBridges.GroupRings.element z) * u = (LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (y * z⁻¹) + LeanBridges.GroupRings.element z⁻¹) * LeanBridges.GroupRings.element a * u := by
  -- 1. ring algebra, from A1, A2, A3
  have m1 := LeanBridges.Groups.commuting a x (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA1 (by group_words) (by group_words))
  have m2 := LeanBridges.Groups.inverting a y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA2 (by group_words) (by group_words))
  have m3 := LeanBridges.Groups.inverting a z (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA3 (by group_words) (by group_words))
  ring_words [m1, m2, m3]

end Parley.Tests.Elaborator.RingAlgebra.AnElementTurnedIntoItsInverse
