module

public import Groups
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Items.Stdlib.Sets

/-! Written from tests/stdlib/groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Groups.WhatASubgroupGoesBackTo

theorem what_a_subgroup_goes_back_to {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (hH4 : f (1 : G) = (1 : K)) (hH5 : ∀ a ∈ (Set.univ : Set G), ∀ b ∈ (Set.univ : Set G), f (a * b) = f a * f b) (hH6 : ∀ a ∈ (Set.univ : Set G), f a⁻¹ = (f a)⁻¹) (H : Subgroup K) :
    LeanBridges.Groups.IsSubgroup {g ∈ (Set.univ : Set G) | f g ∈ (H : Set K)} := by
  set! S : Set G := {g ∈ (Set.univ : Set G) | f g ∈ (H : Set K)} with hD1
  change LeanBridges.Groups.IsSubgroup S
  -- 1. mun:set-builder-subset, from D1
  have s1 : S ⊆ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)))
  -- 2. mun:subgroup-identity, from H7
  have s2 : (1 : K) ∈ (H : Set K) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_identity (G := K) (H := H))
  -- 3. substitute i = f(e) (H4) into line 2
  have s3 : f (1 : G) ∈ (H : Set K) := Eq.subst (motive := (fun t : K => t ∈ (H : Set K))) hH4.symm s2
  -- 4. axi:group-identity-closed
  have s4 : (1 : G) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity_closed (G := G))
  -- 5. def:set-builder u := e, from D1, 3, 4
  have s5 : (1 : G) ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := (1 : G)))).mpr ⟨Set.mem_univ _, s3⟩
  -- 6. proof
  have s6 : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    intro a hK1
    intro b hK2
    -- 6.1. def:set-builder u := a, from D1, K1
    have s6_1a : a ∈ (Set.univ : Set G) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := a))).mp hK1).1
    have s6_1b : f a ∈ (H : Set K) := by
      have hI : f a ∈ (H : Set K) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := a))).mp hK1).2)
      exact hI
    -- 6.2. def:set-builder u := b, from D1, K2
    have s6_2a : b ∈ (Set.univ : Set G) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := b))).mp hK2).1
    have s6_2b : f b ∈ (H : Set K) := by
      have hI : f b ∈ (H : Set K) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := b))).mp hK2).2)
      exact hI
    -- 6.3. axi:group-closed, from 6.1, 6.2
    have s6_3 : a * b ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a) (b := b) (Set.mem_univ _) (Set.mem_univ _))
    -- 6.4. mun:subgroup-closed, from H7, 6.1, 6.2
    have s6_4 : f a * f b ∈ (H : Set K) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_closed (G := K) (H := H) (a := f a) s6_1b (b := f b) s6_2b)
    -- 6.5. instantiate a := a, b := b in H5, from 6.1, 6.2
    have s6_5 : f (a * b) = f a * f b := by exact (hH5 a (Set.mem_univ _) b (Set.mem_univ _))
    -- 6.6. substitute f(a)·f(b) = f(a·b) (line 6.5) into line 6.4
    have s6_6 : f (a * b) ∈ (H : Set K) := Eq.subst (motive := (fun t : K => t ∈ (H : Set K))) s6_5.symm s6_4
    -- 6.7. def:set-builder u := a·b, from D1, 6.3, 6.6
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := a * b))).mpr ⟨Set.mem_univ _, s6_6⟩
  -- 7. proof
  have s7 : ∀ a ∈ S, a⁻¹ ∈ S := by
    intro a hK1
    -- 7.1. def:set-builder u := a, from D1, K1
    have s7_1a : a ∈ (Set.univ : Set G) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := a))).mp hK1).1
    have s7_1b : f a ∈ (H : Set K) := by
      have hI : f a ∈ (H : Set K) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := a))).mp hK1).2)
      exact hI
    -- 7.2. axi:group-inverse-closed, from 7.1
    have s7_2 : a⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := a) (Set.mem_univ _))
    -- 7.3. mun:subgroup-inverse, from H7, 7.1
    have s7_3 : (f a)⁻¹ ∈ (H : Set K) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_inverse (G := K) (H := H) (a := f a) s7_1b)
    -- 7.4. instantiate a := a in H6, from 7.1
    have s7_4 : f a⁻¹ = (f a)⁻¹ := by exact (hH6 a (Set.mem_univ _))
    -- 7.5. substitute f(a)⁻¹ = f(a⁻¹) (line 7.4) into line 7.3
    have s7_5 : f a⁻¹ ∈ (H : Set K) := Eq.subst (motive := (fun t : K => t ∈ (H : Set K))) s7_4.symm s7_3
    -- 7.6. def:set-builder u := a⁻¹, from D1, 7.2, 7.5
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := a⁻¹))).mpr ⟨Set.mem_univ _, s7_5⟩
  -- 8. thm:subgroup-from-its-laws, from 1, 5, 6, 7
  exact (Parley.Items.Stdlib.Groups.thm_subgroup_from_its_laws (G := G) (H := S) s1 s5 s6 s7)

end Parley.Tests.Stdlib.Groups.WhatASubgroupGoesBackTo
