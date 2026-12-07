module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/wiedijk/lagrange.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Lagrange.CosetWithin

lemma coset_within {G : Type*} [Group G] (H : Subgroup G) (g : G) (hH3 : g ∈ (Set.univ : Set G)) :
    (g * ·) '' (H : Set G) ⊆ (Set.univ : Set G) := by
  -- 1. mun:subgroup-within, from H2
  have s1 : (H : Set G) ⊆ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_within (G := G) (H := H))
  -- 2. proof
  have s2 : ∀ u ∈ (g * ·) '' (H : Set G), u ∈ (Set.univ : Set G) := by
    intro u hK1
    -- 2.1. obtain h: def:coset, from H2, H3, K1
    obtain ⟨h, s2_1a, s2_1b⟩ := ((Parley.Items.Stdlib.Groups.def_coset (G := G) (g := g) (u := u) (H := H) (Set.mem_univ _))).mp hK1
    -- 2.2. mun:in-subset, from 1, 2.1
    have s2_2 : h ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (H : Set G)) (Y := (Set.univ : Set G)) (u := h) s1 s2_1a)
    -- 2.3. axi:group-closed a := g, b := h, from H3, 2.2
    have s2_3 : g * h ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := g) (b := h) (Set.mem_univ _) (Set.mem_univ _))
    -- 2.4. substitute u = g·h (line 2.1) into line 2.3
    exact Eq.subst (motive := (fun t : G => t ∈ (Set.univ : Set G))) s2_1b.symm s2_3
  -- 3. def:subset, from 2
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := (g * ·) '' (H : Set G)) (Y := (Set.univ : Set G)))).mpr (by intro t _; exact Set.mem_univ _)

end Parley.Proofs.Wiedijk.Lagrange.CosetWithin
