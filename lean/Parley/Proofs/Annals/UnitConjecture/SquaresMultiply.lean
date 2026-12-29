module

public import Groups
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.PowersCommute
public import Parley.Proofs.Annals.UnitConjecture.XyzCommute

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.SquaresMultiply

lemma squares_multiply {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (hH4 : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) (hH5 : a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) (i : ℤ) (j : ℤ) (k : ℤ) (p : ℤ) (q : ℤ) (r : ℤ) :
    a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r)) = a ^ (2 * (i + p)) * b ^ (2 * (j + q)) * (a * b) ^ (2 * (k + r)) := by
  -- 1. lem:xyz-commute, from H2, H3, H4, H5
  have s1a : a ^ (2 : ℤ) * b ^ (2 : ℤ) = b ^ (2 : ℤ) * a ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.XyzCommute.xyz_commute (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).1
  have s1b : a ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * a ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.XyzCommute.xyz_commute (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.1
  have s1c : b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * b ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.XyzCommute.xyz_commute (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.2
  -- 2. axi:group-closed, from H2, H3
  have s2 : a * b ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a) (b := b) (Set.mem_univ _) (Set.mem_univ _))
  -- 3. mun:power-closed g := a, n := 2, from H2
  have s3 : a ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 4. mun:power-closed g := b, n := 2, from H3
  have s4 : b ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := b) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 5. mun:power-closed g := a·b, n := 2, from 2
  have s5 : (a * b) ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a * b) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 6. lem:powers-commute u := a², v := b², m := p, n := j, from 1, 3, 4
  have s6 : (a ^ (2 : ℤ)) ^ p * (b ^ (2 : ℤ)) ^ j = (b ^ (2 : ℤ)) ^ j * (a ^ (2 : ℤ)) ^ p := by exact (Parley.Proofs.Annals.UnitConjecture.PowersCommute.powers_commute (G := G) (u := a ^ (2 : ℤ)) (Set.mem_univ _) (v := b ^ (2 : ℤ)) (Set.mem_univ _) (m := p) (n := j) s1a)
  -- 7. lem:powers-commute u := a², v := (a·b)², m := p, n := k, from 1, 3, 5
  have s7 : (a ^ (2 : ℤ)) ^ p * ((a * b) ^ (2 : ℤ)) ^ k = ((a * b) ^ (2 : ℤ)) ^ k * (a ^ (2 : ℤ)) ^ p := by exact (Parley.Proofs.Annals.UnitConjecture.PowersCommute.powers_commute (G := G) (u := a ^ (2 : ℤ)) (Set.mem_univ _) (v := (a * b) ^ (2 : ℤ)) (Set.mem_univ _) (m := p) (n := k) s1b)
  -- 8. lem:powers-commute u := b², v := (a·b)², m := q, n := k, from 1, 4, 5
  have s8 : (b ^ (2 : ℤ)) ^ q * ((a * b) ^ (2 : ℤ)) ^ k = ((a * b) ^ (2 : ℤ)) ^ k * (b ^ (2 : ℤ)) ^ q := by exact (Parley.Proofs.Annals.UnitConjecture.PowersCommute.powers_commute (G := G) (u := b ^ (2 : ℤ)) (Set.mem_univ _) (v := (a * b) ^ (2 : ℤ)) (Set.mem_univ _) (m := q) (n := k) s1c)
  -- 9. calculation
  calc a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * (a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r)) = a ^ (2 * i) * b ^ (2 * j) * a ^ (2 * p) * (a * b) ^ (2 * k) * b ^ (2 * q) * (a * b) ^ (2 * r) := LeanBridges.Groups.multiplied_equation (a ^ (2 * i) * b ^ (2 * j)) (b ^ (2 * q) * (a * b) ^ (2 * r)) (Eq.symm s7) (by group_words) (by group_words)
    _ = a ^ (2 * i) * a ^ (2 * p) * b ^ (2 * j) * (a * b) ^ (2 * k) * b ^ (2 * q) * (a * b) ^ (2 * r) := LeanBridges.Groups.multiplied_equation (a ^ (2 * i)) ((a * b) ^ (2 * k) * b ^ (2 * q) * (a * b) ^ (2 * r)) (Eq.symm s6) (by group_words) (by group_words)
    _ = a ^ (2 * (i + p)) * b ^ (2 * (j + q)) * (a * b) ^ (2 * (k + r)) := LeanBridges.Groups.multiplied_equation (a ^ (2 * i + 2 * p) * b ^ (2 * j)) ((a * b) ^ (2 * r)) (Eq.symm s8) (by group_words) (by group_words)

end Parley.Proofs.Annals.UnitConjecture.SquaresMultiply
