module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.InverseKept
public import Parley.Proofs.Annals.UnitConjecture.PowersKept
public import Parley.Proofs.Setmm.GroupCancellation.QuotientIsIdentity

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.RelatorKept

lemma relator_kept {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (hH4 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), f (g * h) = f g * f h) (c : G) (hH5 : c ∈ (Set.univ : Set G)) (d : G) (hH6 : d ∈ (Set.univ : Set G)) :
    (f (d⁻¹ * c ^ (2 : ℤ) * d * (c ^ (-2 : ℤ))⁻¹) = (1 : K) ↔ (f d)⁻¹ * f c ^ (2 : ℤ) * f d = f c ^ (-2 : ℤ)) := by
  -- 1. axi:group-inverse-closed a := d, from H6
  have s1 : d⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := d) (Set.mem_univ _))
  -- 2. mun:power-closed g := c, n := 2, from H5
  have s2 : c ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := c) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 3. mun:power-closed g := c, n := −2, from H5
  have s3 : c ^ (-2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := c) (Set.mem_univ _) (n := (-2 : ℤ)))
  -- 4. axi:group-inverse-closed a := c⁻², from 3
  have s4 : (c ^ (-2 : ℤ))⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := c ^ (-2 : ℤ)) (Set.mem_univ _))
  -- 5. axi:group-closed a := d⁻¹, b := c², from 1, 2
  have s5 : d⁻¹ * c ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := d⁻¹) (b := c ^ (2 : ℤ)) (Set.mem_univ _) (Set.mem_univ _))
  -- 6. axi:group-closed a := d⁻¹·c², b := d, from H6, 5
  have s6 : d⁻¹ * c ^ (2 : ℤ) * d ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := d⁻¹ * c ^ (2 : ℤ)) (b := d) (Set.mem_univ _) (Set.mem_univ _))
  -- 7. lem:powers-kept g := c, from H4, H5
  have s7a : f (c ^ (2 : ℤ)) = f c ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.PowersKept.powers_kept (G := G) (K := K) (f := f) (Set.mapsTo_univ _ _) hH4 (g := c) (Set.mem_univ _)).1
  have s7b : f (c ^ (-2 : ℤ)) = f c ^ (-2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.PowersKept.powers_kept (G := G) (K := K) (f := f) (Set.mapsTo_univ _ _) hH4 (g := c) (Set.mem_univ _)).2
  -- 8. lem:inverse-kept g := d, from H4, H6
  have s8 : f d⁻¹ = (f d)⁻¹ := by exact (Parley.Proofs.Annals.UnitConjecture.InverseKept.inverse_kept (G := G) (K := K) (f := f) (Set.mapsTo_univ _ _) hH4 (g := d) (Set.mem_univ _))
  -- 9. lem:inverse-kept g := c⁻², from H4, 3
  have s9 : f (c ^ (-2 : ℤ))⁻¹ = (f (c ^ (-2 : ℤ)))⁻¹ := by exact (Parley.Proofs.Annals.UnitConjecture.InverseKept.inverse_kept (G := G) (K := K) (f := f) (Set.mapsTo_univ _ _) hH4 (g := c ^ (-2 : ℤ)) (Set.mem_univ _))
  -- 10. instantiate g := d⁻¹, h := c² in H4, from 1, 2
  have s10 : f (d⁻¹ * c ^ (2 : ℤ)) = f d⁻¹ * f (c ^ (2 : ℤ)) := by exact (hH4 d⁻¹ (Set.mem_univ _) (c ^ (2 : ℤ)) (Set.mem_univ _))
  -- 11. instantiate g := d⁻¹·c², h := d in H4, from H6, 5
  have s11 : f (d⁻¹ * c ^ (2 : ℤ) * d) = f (d⁻¹ * c ^ (2 : ℤ)) * f d := by exact (hH4 (d⁻¹ * c ^ (2 : ℤ)) (Set.mem_univ _) d (Set.mem_univ _))
  -- 12. calculation
  have s12 : f (d⁻¹ * c ^ (2 : ℤ) * d * (c ^ (-2 : ℤ))⁻¹) = (f d)⁻¹ * f c ^ (2 : ℤ) * f d * (f c ^ (-2 : ℤ))⁻¹ := by
    calc f (d⁻¹ * c ^ (2 : ℤ) * d * (c ^ (-2 : ℤ))⁻¹) = f (d⁻¹ * c ^ (2 : ℤ) * d) * f (c ^ (-2 : ℤ))⁻¹ := by exact (hH4 (d⁻¹ * c ^ (2 : ℤ) * d) (Set.mem_univ _) (c ^ (-2 : ℤ))⁻¹ (Set.mem_univ _))
      _ = f (d⁻¹ * c ^ (2 : ℤ)) * f d * f (c ^ (-2 : ℤ))⁻¹ := congrArg (fun t : K => t * f (c ^ (-2 : ℤ))⁻¹) s11
      _ = f d⁻¹ * f (c ^ (2 : ℤ)) * f d * f (c ^ (-2 : ℤ))⁻¹ := congrArg (fun t : K => t * f d * f (c ^ (-2 : ℤ))⁻¹) s10
      _ = (f d)⁻¹ * f (c ^ (2 : ℤ)) * f d * f (c ^ (-2 : ℤ))⁻¹ := congrArg (fun t : K => t * f (c ^ (2 : ℤ)) * f d * f (c ^ (-2 : ℤ))⁻¹) s8
      _ = (f d)⁻¹ * f c ^ (2 : ℤ) * f d * f (c ^ (-2 : ℤ))⁻¹ := congrArg (fun t : K => (f d)⁻¹ * t * f d * f (c ^ (-2 : ℤ))⁻¹) s7a
      _ = (f d)⁻¹ * f c ^ (2 : ℤ) * f d * (f (c ^ (-2 : ℤ)))⁻¹ := congrArg (fun t : K => (f d)⁻¹ * f c ^ (2 : ℤ) * f d * t) s9
      _ = (f d)⁻¹ * f c ^ (2 : ℤ) * f d * (f c ^ (-2 : ℤ))⁻¹ := congrArg (fun t : K => (f d)⁻¹ * f c ^ (2 : ℤ) * f d * t⁻¹) s7b
  -- 13. axi:group-inverse-closed G := K, a := f(d), from H3, H6
  have s13 : (f d)⁻¹ ∈ (Set.univ : Set K) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := K) (a := f d) (Set.mem_univ _))
  -- 14. mun:power-closed G := K, g := f(c), n := 2, from H3, H5
  have s14 : f c ^ (2 : ℤ) ∈ (Set.univ : Set K) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := K) (g := f c) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 15. mun:power-closed G := K, g := f(c), n := −2, from H3, H5
  have s15 : f c ^ (-2 : ℤ) ∈ (Set.univ : Set K) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := K) (g := f c) (Set.mem_univ _) (n := (-2 : ℤ)))
  -- 16. axi:group-closed G := K, a := f(d)⁻¹, b := f(c)², from 13, 14
  have s16 : (f d)⁻¹ * f c ^ (2 : ℤ) ∈ (Set.univ : Set K) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := K) (a := (f d)⁻¹) (b := f c ^ (2 : ℤ)) (Set.mem_univ _) (Set.mem_univ _))
  -- 17. axi:group-closed G := K, a := f(d)⁻¹·f(c)², b := f(d), from H3, H6, 16
  have s17 : (f d)⁻¹ * f c ^ (2 : ℤ) * f d ∈ (Set.univ : Set K) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := K) (a := (f d)⁻¹ * f c ^ (2 : ℤ)) (b := f d) (Set.mem_univ _) (Set.mem_univ _))
  -- 18. thm:quotient-is-identity G := K, a := f(d)⁻¹·f(c)²·f(d), b := f(c)⁻², from 15, 17
  have s18 : (f d)⁻¹ * f c ^ (2 : ℤ) * f d * (f c ^ (-2 : ℤ))⁻¹ = (1 : K) ↔ (f d)⁻¹ * f c ^ (2 : ℤ) * f d = f c ^ (-2 : ℤ) := by exact (Parley.Proofs.Setmm.GroupCancellation.QuotientIsIdentity.quotient_is_identity (G := K) (a := (f d)⁻¹ * f c ^ (2 : ℤ) * f d) (Set.mem_univ _) (b := f c ^ (-2 : ℤ)) (Set.mem_univ _))
  -- 19. substitute f(d)⁻¹·f(c)²·f(d)·(f(c)⁻²)⁻¹ = f(d⁻¹·c²·d·(c⁻²)⁻¹) (line 12) into line 18
  exact Eq.subst (motive := (fun t : K => t = (1 : K) ↔ (f d)⁻¹ * f c ^ (2 : ℤ) * f d = f c ^ (-2 : ℤ))) s12.symm s18

end Parley.Proofs.Annals.UnitConjecture.RelatorKept
