module

public import GroupRings
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-membership.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupMembership.ASumInTheRing

theorem a_sum_in_the_ring {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) (y : G) (hH3 : y ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH4 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element (x * y⁻¹)) * (u + (0 : MonoidAlgebra (ZMod 2) G)) + LeanBridges.GroupRings.element x ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := by
  -- 1. membership
  exact Set.mem_univ _

end Parley.Tests.Elaborator.GroupMembership.ASumInTheRing
