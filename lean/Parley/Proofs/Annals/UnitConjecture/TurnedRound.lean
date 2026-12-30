module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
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

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.TurnedRound

lemma turned_round {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (hH4 : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) (hH5 : a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) :
    a * b ^ (2 : ℤ) = b ^ (-2 : ℤ) * a ∧ b * a ^ (2 : ℤ) = a ^ (-2 : ℤ) * b ∧ a * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * a ∧ b * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * b := by
  -- 1. group algebra, from H5
  have s1 : a * b ^ (2 : ℤ) = b ^ (-2 : ℤ) * a := LeanBridges.Groups.multiplied_equation (b ^ (-2 : ℤ) * a) (b ^ (2 : ℤ)) hH5 (by group_words) (by group_words)
  -- 2. group algebra, from H4
  have s2 : b * a ^ (2 : ℤ) = a ^ (-2 : ℤ) * b := LeanBridges.Groups.multiplied_equation (a ^ (-2 : ℤ) * b) (a ^ (2 : ℤ)) hH4 (by group_words) (by group_words)
  -- 3. calculation
  have s3 : a * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * a := by
    calc a * (a * b) ^ (2 : ℤ) = a ^ (2 : ℤ) * b⁻¹ * a * b⁻¹ := LeanBridges.Groups.multiplied_equation (a ^ (2 : ℤ) * b) b⁻¹ s1 (by group_words) (by group_words)
      _ = (a * b) ^ (-2 : ℤ) * a := LeanBridges.Groups.multiplied_equation b⁻¹ (b⁻¹ * a * b⁻¹) s2 (by group_words) (by group_words)
  -- 4. calculation
  have s4 : b * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * b := by
    calc b * (a * b) ^ (2 : ℤ) = b⁻¹ * a * b⁻¹ * a * b := LeanBridges.Groups.multiplied_equation b (b⁻¹ * a * b) s1 (by group_words) (by group_words)
      _ = (a * b) ^ (-2 : ℤ) * b := LeanBridges.Groups.multiplied_equation (b⁻¹ * a⁻¹ * b⁻¹) (b⁻¹ * a * b) s2 (by group_words) (by group_words)
  -- 5. join 1, 2, 3, 4
  have s5a : a * b ^ (2 : ℤ) = b ^ (-2 : ℤ) * a := s1
  have s5b : b * a ^ (2 : ℤ) = a ^ (-2 : ℤ) * b := s2
  have s5c : a * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * a := s3
  have s5d : b * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * b := s4
  exact ⟨s5a, s5b, s5c, s5d⟩

end Parley.Proofs.Annals.UnitConjecture.TurnedRound
