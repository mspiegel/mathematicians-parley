module

public import GroupRings
public import Groups
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/ring-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RingAlgebra.ALineThatMovesTheOtherWay

theorem a_line_that_moves_the_other_way {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (y : G) (hH4 : y ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH5 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hA1 : y * a = a * y⁻¹) (hA2 : y * b = b * y⁻¹) :
    ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element (a * b)) * (LeanBridges.GroupRings.element (y ^ (2 : ℤ)) + LeanBridges.GroupRings.element y) * u = LeanBridges.GroupRings.element y * (LeanBridges.GroupRings.element y + (1 : MonoidAlgebra (ZMod 2) G)) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element (a * b)) * u := by
  -- 1. ring algebra, from A1, A2
  have m1 := LeanBridges.Groups.inverting a y (LeanBridges.Groups.multiplied_equation y⁻¹ y hA1 (by group_words) (by group_words))
  have m2 := LeanBridges.Groups.inverting b y (LeanBridges.Groups.multiplied_equation y⁻¹ y hA2 (by group_words) (by group_words))
  ring_words [m1, m2]

end Parley.Tests.Elaborator.RingAlgebra.ALineThatMovesTheOtherWay
