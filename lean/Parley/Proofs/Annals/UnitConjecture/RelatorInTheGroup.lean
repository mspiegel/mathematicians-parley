module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.RelatorInTheGroup

lemma relator_in_the_group {G : Type*} [Group G] (c : G) (hH2 : c ∈ (Set.univ : Set G)) (d : G) (hH3 : d ∈ (Set.univ : Set G)) :
    d⁻¹ * c ^ (2 : ℤ) * d * (c ^ (-2 : ℤ))⁻¹ ∈ (Set.univ : Set G) := by
  -- 1. axi:group-inverse-closed a := d, from H3
  have s1 : d⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := d) (Set.mem_univ _))
  -- 2. mun:power-closed g := c, n := 2, from H2
  have s2 : c ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := c) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 3. mun:power-closed g := c, n := −2, from H2
  have s3 : c ^ (-2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := c) (Set.mem_univ _) (n := (-2 : ℤ)))
  -- 4. axi:group-inverse-closed a := c⁻², from 3
  have s4 : (c ^ (-2 : ℤ))⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := c ^ (-2 : ℤ)) (Set.mem_univ _))
  -- 5. axi:group-closed a := d⁻¹, b := c², from 1, 2
  have s5 : d⁻¹ * c ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := d⁻¹) (b := c ^ (2 : ℤ)) (Set.mem_univ _) (Set.mem_univ _))
  -- 6. axi:group-closed a := d⁻¹·c², b := d, from H3, 5
  have s6 : d⁻¹ * c ^ (2 : ℤ) * d ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := d⁻¹ * c ^ (2 : ℤ)) (b := d) (Set.mem_univ _) (Set.mem_univ _))
  -- 7. axi:group-closed a := d⁻¹·c²·d, b := (c⁻²)⁻¹, from 4, 6
  exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := d⁻¹ * c ^ (2 : ℤ) * d) (b := (c ^ (-2 : ℤ))⁻¹) (Set.mem_univ _) (Set.mem_univ _))

end Parley.Proofs.Annals.UnitConjecture.RelatorInTheGroup
