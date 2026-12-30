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
public import Parley.Items.Stdlib.GroupRings

/-! Written from tests/stdlib/group-rings.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.GroupRings.ASumInTheRing

theorem a_sum_in_the_ring {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH3 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u + (0 : MonoidAlgebra (ZMod 2) G) ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := by
  -- 1. thm:ring-one
  have s1a : (1 : MonoidAlgebra (ZMod 2) G) ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := by exact (Parley.Items.Stdlib.GroupRings.thm_ring_one_1 (G := G))
  have s1b : (1 : MonoidAlgebra (ZMod 2) G) = LeanBridges.GroupRings.element (1 : G) := by exact (Parley.Items.Stdlib.GroupRings.thm_ring_one_2 (G := G))
  -- 2. mun:element-in-ring, from H2
  have s2 : LeanBridges.GroupRings.element x ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := by exact (Parley.Items.Stdlib.GroupRings.mun_element_in_ring (G := G) (g := x) (Set.mem_univ _))
  -- 3. mun:ring-sum-closed, from 1, 2
  have s3 : (1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := by exact (Parley.Items.Stdlib.GroupRings.mun_ring_sum_closed (G := G) (u := (1 : MonoidAlgebra (ZMod 2) G)) (v := LeanBridges.GroupRings.element x) (Set.mem_univ _) (Set.mem_univ _))
  -- 4. mun:ring-product-closed, from H3, 3
  have s4 : ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := by exact (Parley.Items.Stdlib.GroupRings.mun_ring_product_closed (G := G) (u := (1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) (v := u) (Set.mem_univ _) (Set.mem_univ _))
  -- 5. mun:zero-in-ring
  have s5 : (0 : MonoidAlgebra (ZMod 2) G) ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := by exact (Parley.Items.Stdlib.GroupRings.mun_zero_in_ring (G := G))
  -- 6. mun:ring-sum-closed, from 4, 5
  exact (Parley.Items.Stdlib.GroupRings.mun_ring_sum_closed (G := G) (u := ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) * u) (v := (0 : MonoidAlgebra (ZMod 2) G)) (Set.mem_univ _) (Set.mem_univ _))

end Parley.Tests.Stdlib.GroupRings.ASumInTheRing
