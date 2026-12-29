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
public import Parley.Proofs.Annals.UnitConjecture.SquaresMultiply

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.SquaresTimesAForm

lemma squares_times_a_form {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (hH4 : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) (hH5 : a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) (g : G) (hH6 : g ∈ (Set.univ : Set G)) (p : ℤ) (q : ℤ) (r : ℤ) (hH10 : ∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), g = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n) :
    (∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * g = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n) := by
  -- 1. obtain i, j, k, m, n from H10
  obtain ⟨i, j, k, m, s1a, n, s1b, s1c⟩ := hH10
  -- 2. lem:squares-multiply i := p, j := q, k := r, p := i, q := j, r := k, from H2, H3, H4, H5
  have s2 : a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k)) = a ^ (2 * (p + i)) * b ^ (2 * (q + j)) * (a * b) ^ (2 * (r + k)) := by exact (Parley.Proofs.Annals.UnitConjecture.SquaresMultiply.squares_multiply (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5 (i := p) (j := q) (k := r) (p := i) (q := j) (r := k))
  -- 3. calculation
  have s3 : a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * g = a ^ (2 * (p + i)) * b ^ (2 * (q + j)) * (a * b) ^ (2 * (r + k)) * a ^ m * b ^ n := by
    calc a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * g = a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * (a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n) := congrArg (fun t : G => a ^ (2 * p) * b ^ (2 * q) * (a * b) ^ (2 * r) * t) s1c
      _ = a ^ (2 * (p + i)) * b ^ (2 * (q + j)) * (a * b) ^ (2 * (r + k)) * a ^ m * b ^ n := LeanBridges.Groups.multiplied_equation (1 : G) (a ^ m * b ^ n) s2 (by group_words) (by group_words)
  -- 4. exhibit, from 1, 3
  exact ⟨p + i, q + j, r + k, m, s1a, n, s1b, s3⟩

end Parley.Proofs.Annals.UnitConjecture.SquaresTimesAForm
