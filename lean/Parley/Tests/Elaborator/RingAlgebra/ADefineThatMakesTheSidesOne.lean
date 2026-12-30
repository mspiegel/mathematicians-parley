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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/ring-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RingAlgebra.ADefineThatMakesTheSidesOne

theorem a_define_that_makes_the_sides_one {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH3 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) = u + LeanBridges.GroupRings.element x * u + u * LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x * u * LeanBridges.GroupRings.element x := by
  set! r : MonoidAlgebra (ZMod 2) G := (1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x with hD1
  -- 1. calculation
  calc ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) = r * u * r := by simp only [hD1] at ⊢
    _ = u + LeanBridges.GroupRings.element x * u + u * LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element x * u * LeanBridges.GroupRings.element x := by
        simp only [hD1] at ⊢
        push_cast at ⊢
        ring_words []

end Parley.Tests.Elaborator.RingAlgebra.ADefineThatMakesTheSidesOne
