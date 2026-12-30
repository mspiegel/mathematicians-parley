module

public import Functions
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups
public import Parley.Proofs.Annals.UnitConjecture.MovedByAPower

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.MovedByTheSquares

lemma moved_by_the_squares {G : Type*} [Group G] (F : G → ℤ → ℤ) (hH2 : Set.MapsTo F (Set.univ : Set G) (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (hH3 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), ∀ x : ℤ, (F (g * h)) x = (F g) ((F h) x)) (a : G) (hH4 : a ∈ (Set.univ : Set G)) (b : G) (hH5 : b ∈ (Set.univ : Set G)) (p : ℤ) (q : ℤ) (r : ℤ) (hH9 : ∀ x : ℤ, (F (a ^ (2 : ℤ))) x = x + p) (hH10 : ∀ x : ℤ, (F (b ^ (2 : ℤ))) x = x + q) (hH11 : ∀ x : ℤ, (F ((a * b) ^ (2 : ℤ))) x = x + r) (i : ℤ) (j : ℤ) (k : ℤ) :
    (∀ x : ℤ, (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k))) x = x + (i * p + j * q + k * r)) := by
  -- 1. axi:group-closed, from H4, H5
  have s1 : a * b ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := a) (b := b) (Set.mem_univ _) (Set.mem_univ _))
  -- 2. mun:power-closed g := a, n := 2, from H4
  have s2 : a ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 3. mun:power-closed g := b, n := 2, from H5
  have s3 : b ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := b) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 4. mun:power-closed g := a·b, n := 2, from 1
  have s4 : (a * b) ^ (2 : ℤ) ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a * b) (Set.mem_univ _) (n := (2 : ℤ)))
  -- 5. mun:power-closed g := a², n := i, from 2
  have s5 : (a ^ (2 : ℤ)) ^ i ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a ^ (2 : ℤ)) (Set.mem_univ _) (n := i))
  -- 6. mun:power-closed g := b², n := j, from 3
  have s6 : (b ^ (2 : ℤ)) ^ j ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := b ^ (2 : ℤ)) (Set.mem_univ _) (n := j))
  -- 7. mun:power-closed g := (a·b)², n := k, from 4
  have s7 : ((a * b) ^ (2 : ℤ)) ^ k ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := (a * b) ^ (2 : ℤ)) (Set.mem_univ _) (n := k))
  -- 8. axi:group-closed a := (b²)ʲ, b := ((a·b)²)ᵏ, from 6, 7
  have s8 : (b ^ (2 : ℤ)) ^ j * ((a * b) ^ (2 : ℤ)) ^ k ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.axi_group_closed (G := G) (a := (b ^ (2 : ℤ)) ^ j) (b := ((a * b) ^ (2 : ℤ)) ^ k) (Set.mem_univ _) (Set.mem_univ _))
  -- 9. group algebra
  have s9 : a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) = (a ^ (2 : ℤ)) ^ i * ((b ^ (2 : ℤ)) ^ j * ((a * b) ^ (2 : ℤ)) ^ k) := by group_words
  -- 10. lem:moved-by-a-power g := a², c := p, from H3, H9, 2
  have s10 : ∀ n : ℤ, ∀ x : ℤ, (F ((a ^ (2 : ℤ)) ^ n)) x = x + n * p := by exact (Parley.Proofs.Annals.UnitConjecture.MovedByAPower.moved_by_a_power (G := G) (F := F) hH2 hH3 (g := a ^ (2 : ℤ)) (Set.mem_univ _) (c := p) hH9)
  -- 11. lem:moved-by-a-power g := b², c := q, from H3, H10, 3
  have s11 : ∀ n : ℤ, ∀ x : ℤ, (F ((b ^ (2 : ℤ)) ^ n)) x = x + n * q := by exact (Parley.Proofs.Annals.UnitConjecture.MovedByAPower.moved_by_a_power (G := G) (F := F) hH2 hH3 (g := b ^ (2 : ℤ)) (Set.mem_univ _) (c := q) hH10)
  -- 12. lem:moved-by-a-power g := (a·b)², c := r, from H3, H11, 4
  have s12 : ∀ n : ℤ, ∀ x : ℤ, (F (((a * b) ^ (2 : ℤ)) ^ n)) x = x + n * r := by exact (Parley.Proofs.Annals.UnitConjecture.MovedByAPower.moved_by_a_power (G := G) (F := F) hH2 hH3 (g := (a * b) ^ (2 : ℤ)) (Set.mem_univ _) (c := r) hH11)
  -- 13. proof
  intro x
  -- 13.1. instantiate n := k, x := x in line 12
  have s13_1 : (F (((a * b) ^ (2 : ℤ)) ^ k)) x = x + k * r := by exact (s12 k x)
  -- 13.2. calculation
  have s13_2 : (F ((b ^ (2 : ℤ)) ^ j * ((a * b) ^ (2 : ℤ)) ^ k)) x = x + k * r + j * q := by
    calc (F ((b ^ (2 : ℤ)) ^ j * ((a * b) ^ (2 : ℤ)) ^ k)) x = (F ((b ^ (2 : ℤ)) ^ j)) ((F (((a * b) ^ (2 : ℤ)) ^ k)) x) := by exact (hH3 ((b ^ (2 : ℤ)) ^ j) (Set.mem_univ _) (((a * b) ^ (2 : ℤ)) ^ k) (Set.mem_univ _) x)
      _ = (F ((b ^ (2 : ℤ)) ^ j)) (x + k * r) := congrArg (fun t : ℤ => (F ((b ^ (2 : ℤ)) ^ j)) t) s13_1
      _ = x + k * r + j * q := by exact (s11 j (x + k * r))
  -- 13.3. calculation
  calc (F (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k))) x = (F ((a ^ (2 : ℤ)) ^ i * ((b ^ (2 : ℤ)) ^ j * ((a * b) ^ (2 : ℤ)) ^ k))) x := congrArg (fun t : G => (F t) x) s9
    _ = (F ((a ^ (2 : ℤ)) ^ i)) ((F ((b ^ (2 : ℤ)) ^ j * ((a * b) ^ (2 : ℤ)) ^ k)) x) := by exact (hH3 ((a ^ (2 : ℤ)) ^ i) (Set.mem_univ _) ((b ^ (2 : ℤ)) ^ j * ((a * b) ^ (2 : ℤ)) ^ k) (Set.mem_univ _) x)
    _ = (F ((a ^ (2 : ℤ)) ^ i)) (x + k * r + j * q) := congrArg (fun t : ℤ => (F ((a ^ (2 : ℤ)) ^ i)) t) s13_2
    _ = x + k * r + j * q + i * p := by exact (s10 i (x + k * r + j * q))
    _ = x + (i * p + j * q + k * r) := by ring1

end Parley.Proofs.Annals.UnitConjecture.MovedByTheSquares
