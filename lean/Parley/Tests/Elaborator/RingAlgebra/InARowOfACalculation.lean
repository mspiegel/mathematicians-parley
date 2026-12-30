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

namespace Parley.Tests.Elaborator.RingAlgebra.InARowOfACalculation

theorem in_a_row_of_a_calculation {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (y : G) (hH3 : y ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH4 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hA1 : a * y = y⁻¹ * a) :
    ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element a) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y) * u = ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element a + LeanBridges.GroupRings.element (y⁻¹ * a)) * u := by
  -- 1. calculation
  calc ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element a) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y) * u = ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element a + LeanBridges.GroupRings.element (a * y)) * u := by ring_words []
    _ = ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element y + LeanBridges.GroupRings.element a + LeanBridges.GroupRings.element (y⁻¹ * a)) * u := by
        have m1 := LeanBridges.Groups.inverting a y (LeanBridges.Groups.multiplied_equation (1 : G) (1 : G) hA1 (by group_words) (by group_words))
        ring_words [m1]

end Parley.Tests.Elaborator.RingAlgebra.InARowOfACalculation
