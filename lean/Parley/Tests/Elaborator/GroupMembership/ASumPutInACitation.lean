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
public import Mathlib.Data.Set.Operations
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

/-! Written from tests/elaborator/group-membership.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupMembership.ASumPutInACitation

theorem a_sum_put_in_a_citation {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH3 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (v : MonoidAlgebra (ZMod 2) G) (hH4 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hH5 : ∀ w ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)), w * v = (0 : MonoidAlgebra (ZMod 2) G)) :
    ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u * v = (0 : MonoidAlgebra (ZMod 2) G) := by
  -- 1. instantiate w := (1 + x)·u in H5
  have r75_1 : ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  exact (hH5 (((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u) (Set.mem_univ _))

end Parley.Tests.Elaborator.GroupMembership.ASumPutInACitation
