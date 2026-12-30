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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-membership.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupMembership.ADefinedSum

theorem a_defined_sum {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH3 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    (1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) ∧ ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u + ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u = (0 : MonoidAlgebra (ZMod 2) G) := by
  set! p : MonoidAlgebra (ZMod 2) G := (1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x with hD1
  change p ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) ∧ p * u + p * u = (0 : MonoidAlgebra (ZMod 2) G)
  -- 1. membership, from D1
  have s1 : p ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := Set.mem_univ _
  -- 2. ring algebra, from 1
  have s2 : p * u + p * u = (0 : MonoidAlgebra (ZMod 2) G) := by ring_words []
  -- 3. join 1, 2
  have s3a : p ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := s1
  have s3b : p * u + p * u = (0 : MonoidAlgebra (ZMod 2) G) := s2
  exact ⟨s3a, s3b⟩

end Parley.Tests.Elaborator.GroupMembership.ADefinedSum
