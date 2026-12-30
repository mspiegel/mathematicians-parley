module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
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
public import Parley.Proofs.Annals.UnitConjecture.Coordinates

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.TheSquareIsNotTheIdentity

lemma the_square_is_not_the_identity.{u} {P : Type u} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (b : P) (hH3 : b ∈ (Set.univ : Set P)) (hH4 : ((((a ∈ (Set.univ : Set P) ∧ b ∈ (Set.univ : Set P)) ∧ b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) ∧ a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) ∧ (∀ H ∈ 𝒫 (Set.univ : Set P), (LeanBridges.Groups.IsSubgroup H ∧ a ∈ H) ∧ b ∈ H → H = (Set.univ : Set P))) ∧ (∀ K : Type u, ∀ _ : Group K, ∀ u ∈ (Set.univ : Set K), ∀ v ∈ (Set.univ : Set K), v⁻¹ * u ^ (2 : ℤ) * v = u ^ (-2 : ℤ) ∧ u⁻¹ * v ^ (2 : ℤ) * u = v ^ (-2 : ℤ) → (∃ f : P → K, Set.MapsTo f (Set.univ : Set P) (Set.univ : Set K) ∧ ((f a = u ∧ f b = v) ∧ (∀ g ∈ (Set.univ : Set P), ∀ h ∈ (Set.univ : Set P), f (g * h) = f g * f h))))) :
    ¬ (1 : P) = a ^ (2 : ℤ) := by
  -- the theorem. contradiction
  intro hS
  -- 1. group algebra, from S
  have s1 : a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) = a ^ (2 * 1 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) := by
    refine (show a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) = a ^ (2 * 1 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) ↔ a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) = a ^ (2 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) by simp only [mul_one]).mpr ?_
    exact LeanBridges.Groups.multiplied_equation (1 : P) (1 : P) hS (by group_words) (by group_words)
  -- 2. lem:coordinates i := 0, j := 0, k := 0, s := 0, t := 0, p := 1, q := 0, r := 0, u := 0, v := 0, from H2, H3, H4, 1
  have r3639_1 : (0 : ℤ) ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
  have s2 : (0 : ℤ) = 1 := by exact (Parley.Proofs.Annals.UnitConjecture.Coordinates.coordinates.{u} (P := P) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 (i := (0 : ℤ)) (j := (0 : ℤ)) (k := (0 : ℤ)) (s := (0 : ℤ)) r3639_1 (t := (0 : ℤ)) r3639_1 (p := (1 : ℤ)) (q := (0 : ℤ)) (r := (0 : ℤ)) (u := (0 : ℤ)) r3639_1 (v := (0 : ℤ)) r3639_1 s1).1
  exact absurd s2 (by norm_num)

end Parley.Proofs.Annals.UnitConjecture.TheSquareIsNotTheIdentity
