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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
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

namespace Parley.Proofs.Annals.UnitConjecture.MinusTwo

lemma minus_two {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) :
    g ^ (-2 : ℤ) = (g ^ (2 : ℤ))⁻¹ := by
  -- 1. mun:power-closed n := 2, from H2
  have s1 : g ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := g) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 2. mun:power-closed n := −2, from H2
  have s2 : g ^ (-2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := g) (Set.mem_univ _) (n := (-2 : ℤ)))
  -- 3. axi:group-inverse-closed a := g², from 1
  have s3 : (g ^ (2 : ℤ))⁻¹ ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse_closed (G := G) (a := g ^ (2 : ℤ)) (Set.mem_univ _))
  -- 4. calculation
  have s4 : g ^ (2 : ℤ) * g ^ (-2 : ℤ) = g ^ (2 : ℤ) * (g ^ (2 : ℤ))⁻¹ := by
    calc g ^ (2 : ℤ) * g ^ (-2 : ℤ) = g ^ (2 + -2 : ℤ) := by exact (Parley.Items.Stdlib.Groups.thm_power_of_a_sum (G := G) (g := g) (Set.mem_univ _) (m := (2 : ℤ)) (n := (-2 : ℤ))).symm
      _ = g ^ (0 : ℤ) := by norm_num
      _ = (1 : G) := by exact (Parley.Items.Stdlib.Groups.mun_power_zero (G := G) (g := g) (Set.mem_univ _))
      _ = g ^ (2 : ℤ) * (g ^ (2 : ℤ))⁻¹ := by exact (Parley.Items.Stdlib.Groups.axi_group_inverse (G := G) (a := g ^ (2 : ℤ)) (Set.mem_univ _)).symm
  -- 5. thm:group-cancel a := g⁻², b := (g²)⁻¹, g := g², from 1, 2, 3, 4
  exact (Parley.Items.Stdlib.Groups.thm_group_cancel (G := G) (a := g ^ (-2 : ℤ)) (b := (g ^ (2 : ℤ))⁻¹) (g := g ^ (2 : ℤ)) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) s4)

end Parley.Proofs.Annals.UnitConjecture.MinusTwo
