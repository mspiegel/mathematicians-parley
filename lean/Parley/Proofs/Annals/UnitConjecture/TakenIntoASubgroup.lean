module

public import Groups
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Parley.Proofs.Annals.UnitConjecture.IdentityKept
public import Parley.Proofs.Annals.UnitConjecture.InverseKept

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.TakenIntoASubgroup

lemma taken_into_a_subgroup {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (hH4 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), f (g * h) = f g * f h) (H : Subgroup K) :
    LeanBridges.Groups.IsSubgroup {g ∈ (Set.univ : Set G) | f g ∈ (H : Set K)} := by
  set! S : Set G := {g ∈ (Set.univ : Set G) | f g ∈ (H : Set K)} with hD2
  change LeanBridges.Groups.IsSubgroup S
  -- 1. mun:set-builder-subset, from D2
  have s1 : S ⊆ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)))
  -- 2. mun:subgroup-identity, from H5
  have s2 : (1 : K) ∈ (H : Set K) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_identity (G := K) (H := H))
  -- 3. lem:identity-kept, from H4
  have s3 : f (1 : G) = (1 : K) := by exact (Parley.Proofs.Annals.UnitConjecture.IdentityKept.identity_kept (G := G) (K := K) (f := f) (Set.mapsTo_univ _ _) hH4)
  -- 4. substitute i = f(e) (line 3) into line 2
  have s4 : f (1 : G) ∈ (H : Set K) := Eq.subst (motive := (fun t : K => t ∈ (H : Set K))) s3.symm s2
  -- 5. axi:group-identity-closed
  have s5 : (1 : G) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_identity_closed (G := G))
  -- 6. def:set-builder u := e, from D2, 4, 5
  have s6 : (1 : G) ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := (1 : G)))).mpr ⟨Set.mem_univ _, s4⟩
  -- 7. proof
  have s7 : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S := by
    intro g hK1
    intro h hK2
    -- 7.1. def:set-builder u := g, from D2, K1
    have s7_1a : g ∈ (Set.univ : Set G) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := g))).mp hK1).1
    have s7_1b : f g ∈ (H : Set K) := by
      have hI : f g ∈ (H : Set K) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := g))).mp hK1).2)
      exact hI
    -- 7.2. def:set-builder u := h, from D2, K2
    have s7_2a : h ∈ (Set.univ : Set G) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := h))).mp hK2).1
    have s7_2b : f h ∈ (H : Set K) := by
      have hI : f h ∈ (H : Set K) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := h))).mp hK2).2)
      exact hI
    -- 7.3. axi:group-closed a := g, b := h, from 7.1, 7.2
    have s7_3 : g * h ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := g) (b := h) (Set.mem_univ _) (Set.mem_univ _))
    -- 7.4. mun:subgroup-closed a := f(g), b := f(h), from H5, 7.1, 7.2
    have s7_4 : f g * f h ∈ (H : Set K) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_closed (G := K) (H := H) (a := f g) s7_1b (b := f h) s7_2b)
    -- 7.5. instantiate g := g, h := h in H4, from 7.1, 7.2
    have s7_5 : f (g * h) = f g * f h := by exact (hH4 g (Set.mem_univ _) h (Set.mem_univ _))
    -- 7.6. substitute f(g)·f(h) = f(g·h) (line 7.5) into line 7.4
    have s7_6 : f (g * h) ∈ (H : Set K) := Eq.subst (motive := (fun t : K => t ∈ (H : Set K))) s7_5.symm s7_4
    -- 7.7. def:set-builder u := g·h, from D2, 7.3, 7.6
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := g * h))).mpr ⟨Set.mem_univ _, s7_6⟩
  -- 8. proof
  have s8 : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hK3
    -- 8.1. def:set-builder u := g, from D2, K3
    have s8_1a : g ∈ (Set.univ : Set G) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := g))).mp hK3).1
    have s8_1b : f g ∈ (H : Set K) := by
      have hI : f g ∈ (H : Set K) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := g))).mp hK3).2)
      exact hI
    -- 8.2. axi:group-inverse-closed a := g, from 8.1
    have s8_2 : g⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := g) (Set.mem_univ _))
    -- 8.3. mun:subgroup-inverse a := f(g), from H5, 8.1
    have s8_3 : (f g)⁻¹ ∈ (H : Set K) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_inverse (G := K) (H := H) (a := f g) s8_1b)
    -- 8.4. lem:inverse-kept, from H4, 8.1
    have s8_4 : f g⁻¹ = (f g)⁻¹ := by exact (Parley.Proofs.Annals.UnitConjecture.InverseKept.inverse_kept (G := G) (K := K) (f := f) (Set.mapsTo_univ _ _) hH4 (g := g) (Set.mem_univ _))
    -- 8.5. substitute f(g)⁻¹ = f(g⁻¹) (line 8.4) into line 8.3
    have s8_5 : f g⁻¹ ∈ (H : Set K) := Eq.subst (motive := (fun t : K => t ∈ (H : Set K))) s8_4.symm s8_3
    -- 8.6. def:set-builder u := g⁻¹, from D2, 8.2, 8.5
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun g : G => f g ∈ (H : Set K))) (X := (Set.univ : Set G)) (u := g⁻¹))).mpr ⟨Set.mem_univ _, s8_5⟩
  -- 9. thm:subgroup-from-its-laws H := S, from 1, 6, 7, 8
  exact (Parley.Items.Stdlib.Groups.thm_subgroup_from_its_laws (G := G) (H := S) s1 s6 s7 s8)

end Parley.Proofs.Annals.UnitConjecture.TakenIntoASubgroup
