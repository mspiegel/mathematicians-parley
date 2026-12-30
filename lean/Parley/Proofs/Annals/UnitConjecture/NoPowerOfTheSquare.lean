module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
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
public import Parley.Proofs.Annals.UnitConjecture.Coordinates

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.NoPowerOfTheSquare

lemma no_power_of_the_square.{u} {P : Type u} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) (n : ℤ) (i : ℤ) (j : ℤ) (k : ℤ) (s : ℤ) (hH9 : s ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (t : ℤ) (hH10 : t ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (hH11 : j ^ 2 + k ^ 2 + s ^ 2 + t ^ 2 ≠ 0) :
    ¬ a ^ (2 * n) = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t := by
  -- the theorem. contradiction
  intro hS
  -- 1. group algebra, from S
  have s1 : a ^ (2 * n) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ s * b ^ t := LeanBridges.Groups.multiplied_equation (1 : P) (1 : P) hS (by group_words) (by group_words)
  -- 2. lem:coordinates i := n, j := 0, k := 0, s := 0, t := 0, p := i, q := j, r := k, u := s, v := t, from H2, H3, H4, H9, H10, 1
  have r3388_1 : (0 : ℤ) ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
  have s2a : n = i := by exact (Parley.Proofs.Annals.UnitConjecture.Coordinates.coordinates.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (i := n) (j := (0 : ℤ)) (k := (0 : ℤ)) (s := (0 : ℤ)) r3388_1 (t := (0 : ℤ)) r3388_1 (p := i) (q := j) (r := k) (u := s) hH9 (v := t) hH10 s1).1
  have s2b : 0 = j := by exact (Parley.Proofs.Annals.UnitConjecture.Coordinates.coordinates.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (i := n) (j := (0 : ℤ)) (k := (0 : ℤ)) (s := (0 : ℤ)) r3388_1 (t := (0 : ℤ)) r3388_1 (p := i) (q := j) (r := k) (u := s) hH9 (v := t) hH10 s1).2.1
  have s2c : 0 = k := by exact (Parley.Proofs.Annals.UnitConjecture.Coordinates.coordinates.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (i := n) (j := (0 : ℤ)) (k := (0 : ℤ)) (s := (0 : ℤ)) r3388_1 (t := (0 : ℤ)) r3388_1 (p := i) (q := j) (r := k) (u := s) hH9 (v := t) hH10 s1).2.2.1
  have s2d : 0 = s := by exact (Parley.Proofs.Annals.UnitConjecture.Coordinates.coordinates.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (i := n) (j := (0 : ℤ)) (k := (0 : ℤ)) (s := (0 : ℤ)) r3388_1 (t := (0 : ℤ)) r3388_1 (p := i) (q := j) (r := k) (u := s) hH9 (v := t) hH10 s1).2.2.2.1
  have s2e : 0 = t := by exact (Parley.Proofs.Annals.UnitConjecture.Coordinates.coordinates.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (i := n) (j := (0 : ℤ)) (k := (0 : ℤ)) (s := (0 : ℤ)) r3388_1 (t := (0 : ℤ)) r3388_1 (p := i) (q := j) (r := k) (u := s) hH9 (v := t) hH10 s1).2.2.2.2
  -- 3. calculation
  have s3 : j ^ 2 + k ^ 2 + s ^ 2 + t ^ 2 = 0 := by
    calc j ^ 2 + k ^ 2 + s ^ 2 + t ^ 2 = 0 ^ 2 + k ^ 2 + s ^ 2 + t ^ 2 := congrArg (fun u : ℤ => u ^ 2 + k ^ 2 + s ^ 2 + t ^ 2) s2b.symm
      _ = 0 ^ 2 + 0 ^ 2 + s ^ 2 + t ^ 2 := congrArg (fun u : ℤ => 0 ^ 2 + u ^ 2 + s ^ 2 + t ^ 2) s2c.symm
      _ = 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + t ^ 2 := congrArg (fun u : ℤ => 0 ^ 2 + 0 ^ 2 + u ^ 2 + t ^ 2) s2d.symm
      _ = 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 := congrArg (fun u : ℤ => 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + u ^ 2) s2e.symm
      _ = 0 := by norm_num
  -- 4. restate H11
  have s4 : j ^ 2 + k ^ 2 + s ^ 2 + t ^ 2 ≠ 0 := by exact hH11
  exact s4 s3

end Parley.Proofs.Annals.UnitConjecture.NoPowerOfTheSquare
