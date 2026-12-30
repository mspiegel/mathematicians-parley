module

public import GroupRings
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-! Written from corpus/stdlib/group-rings.records by parley build lean. -/

public section

namespace Parley.Items.Stdlib.GroupRings

theorem mun_ring_sum_closed {G : Type*} [Group G] (u : MonoidAlgebra (ZMod 2) G) (v : MonoidAlgebra (ZMod 2) G) (h1 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (h2 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    u + v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) :=
  Set.mem_univ _

theorem mun_ring_product_closed {G : Type*} [Group G] (u : MonoidAlgebra (ZMod 2) G) (v : MonoidAlgebra (ZMod 2) G) (h1 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (h2 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    u * v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) :=
  Set.mem_univ _

theorem mun_element_in_ring {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) :
    LeanBridges.GroupRings.element g ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) :=
  Set.mem_univ _

theorem mun_zero_in_ring {G : Type*} [Group G] :
    (0 : MonoidAlgebra (ZMod 2) G) ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) :=
  Set.mem_univ _

theorem thm_ring_one_1 {G : Type*} [Group G] :
    (1 : MonoidAlgebra (ZMod 2) G) ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) :=
  Set.mem_univ _

theorem thm_ring_one_2 {G : Type*} [Group G] :
    (1 : MonoidAlgebra (ZMod 2) G) = LeanBridges.GroupRings.element (1 : G) :=
  LeanBridges.GroupRings.ring_one

theorem mun_coefficient_zero_or_one {G : Type*} [Group G] (g : G) (u : MonoidAlgebra (ZMod 2) G) (h1 : g ∈ (Set.univ : Set G)) (h2 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    LeanBridges.GroupRings.coefficient g u ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) :=
  LeanBridges.GroupRings.coefficient_zero_or_one g u h1 h2

theorem thm_coefficient_of_a_sum {G : Type*} [Group G] (g : G) (u : MonoidAlgebra (ZMod 2) G) (v : MonoidAlgebra (ZMod 2) G) (h1 : g ∈ (Set.univ : Set G)) (h2 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (h3 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    LeanBridges.GroupRings.coefficient g (u + v) ≡ LeanBridges.GroupRings.coefficient g u + LeanBridges.GroupRings.coefficient g v [ZMOD (2 : ℤ)] :=
  LeanBridges.GroupRings.coefficient_of_a_sum g u v h1 h2 h3

theorem thm_coefficient_of_itself_1 {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) :
    LeanBridges.GroupRings.element g ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) :=
  Set.mem_univ _

theorem thm_coefficient_of_itself_2 {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) :
    LeanBridges.GroupRings.coefficient g (LeanBridges.GroupRings.element g) = 1 :=
  LeanBridges.GroupRings.coefficient_of_itself g h1

theorem thm_coefficient_of_another_1 {G : Type*} [Group G] (g : G) (h : G) (h1 : g ∈ (Set.univ : Set G)) (h2 : h ∈ (Set.univ : Set G)) (h3 : ¬ g = h) :
    LeanBridges.GroupRings.element h ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) :=
  Set.mem_univ _

theorem thm_coefficient_of_another_2 {G : Type*} [Group G] (g : G) (h : G) (h1 : g ∈ (Set.univ : Set G)) (h2 : h ∈ (Set.univ : Set G)) (h3 : ¬ g = h) :
    LeanBridges.GroupRings.coefficient g (LeanBridges.GroupRings.element h) = 0 :=
  LeanBridges.GroupRings.coefficient_of_another g h h1 h2 h3

theorem thm_coefficient_in_zero_1 {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) :
    (0 : MonoidAlgebra (ZMod 2) G) ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) :=
  Set.mem_univ _

theorem thm_coefficient_in_zero_2 {G : Type*} [Group G] (g : G) (h1 : g ∈ (Set.univ : Set G)) :
    LeanBridges.GroupRings.coefficient g (0 : MonoidAlgebra (ZMod 2) G) = 0 :=
  LeanBridges.GroupRings.coefficient_in_zero g h1

end Parley.Items.Stdlib.GroupRings
