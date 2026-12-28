module

public import Mathlib.Algebra.Group.Defs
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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.IdentityKept

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.InverseKept

lemma inverse_kept {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (hH4 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), f (g * h) = f g * f h) (g : G) (hH5 : g ∈ (Set.univ : Set G)) :
    f g⁻¹ = (f g)⁻¹ := by
  -- 1. axi:group-inverse-closed, from H5
  have s1 : g⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := g) (Set.mem_univ _))
  -- 2. axi:group-inverse-closed G := K, a := f(g), from H3, H5
  have s2 : (f g)⁻¹ ∈ (Set.univ : Set K) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := K) (a := f g) (Set.mem_univ _))
  -- 3. instantiate g := g, h := g⁻¹ in H4, from H5, 1
  have s3 : f (g * g⁻¹) = f g * f g⁻¹ := by exact (hH4 g (Set.mem_univ _) g⁻¹ (Set.mem_univ _))
  -- 4. axi:group-inverse a := g, from H5
  have s4 : g * g⁻¹ = (1 : G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse (G := G) (a := g) (Set.mem_univ _))
  -- 5. calculation
  have s5 : f g * f g⁻¹ = f g * (f g)⁻¹ := by
    calc f g * f g⁻¹ = f (g * g⁻¹) := s3.symm
      _ = f (1 : G) := congrArg (fun t : G => f t) s4
      _ = (1 : K) := by exact (Parley.Proofs.Annals.UnitConjecture.IdentityKept.identity_kept (G := G) (K := K) (f := f) (Set.mapsTo_univ _ _) hH4)
      _ = f g * (f g)⁻¹ := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse (G := K) (a := f g) (Set.mem_univ _)).symm
  -- 6. thm:group-cancel G := K, a := f(g⁻¹), b := f(g)⁻¹, g := f(g), from H3, H5, 1, 2, 5
  exact (Parley.Items.Stdlib.Groups.thm_group_cancel (G := K) (a := f g⁻¹) (b := (f g)⁻¹) (g := f g) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) s5)

end Parley.Proofs.Annals.UnitConjecture.InverseKept
