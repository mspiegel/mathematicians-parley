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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from proofs/wiedijk/lagrange.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Lagrange.CosetMember

lemma coset_member {G : Type*} [Group G] (H : Subgroup G) (g : G) (hH3 : g ∈ (Set.univ : Set G)) :
    g ∈ (g * ·) '' (H : Set G) := by
  -- 1. mun:subgroup-identity, from H2
  have s1 : (1 : G) ∈ (H : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_identity (G := G) (H := H))
  -- 2. axi:group-identity a := g, from H3
  have s2 : g * (1 : G) = g := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := g) (Set.mem_univ _))
  -- 3. def:coset u := g, from H2, H3, 1, 2
  exact ((Parley.Items.Stdlib.Groups.def_coset (G := G) (g := g) (u := g) (H := H) (Set.mem_univ _))).mpr ⟨(1 : G), s1, s2.symm⟩

end Parley.Proofs.Wiedijk.Lagrange.CosetMember
