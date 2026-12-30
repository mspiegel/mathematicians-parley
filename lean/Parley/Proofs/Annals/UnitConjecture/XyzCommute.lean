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
public import Parley.Proofs.Annals.UnitConjecture.TurnedRound

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.XyzCommute

lemma xyz_commute {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (hH4 : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) (hH5 : a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) :
    a ^ (2 : ℤ) * b ^ (2 : ℤ) = b ^ (2 : ℤ) * a ^ (2 : ℤ) ∧ a ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * a ^ (2 : ℤ) ∧ b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * b ^ (2 : ℤ) := by
  -- 1. lem:turned-round, from H2, H3, H4, H5
  have s1a : a * b ^ (2 : ℤ) = b ^ (-2 : ℤ) * a := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).1
  have s1b : b * a ^ (2 : ℤ) = a ^ (-2 : ℤ) * b := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.1
  have s1c : a * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * a := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.2.1
  have s1d : b * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * b := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.2.2
  -- 2. calculation
  have s2 : a ^ (2 : ℤ) * b ^ (2 : ℤ) = b ^ (2 : ℤ) * a ^ (2 : ℤ) := by
    calc a ^ (2 : ℤ) * b ^ (2 : ℤ) = a * b ^ (-2 : ℤ) * a := LeanBridges.Groups.multiplied_equation a (1 : G) s1a (by group_words) (by group_words)
      _ = b ^ (2 : ℤ) * a ^ (2 : ℤ) := LeanBridges.Groups.multiplied_equation (b ^ (2 : ℤ)) (b ^ (-2 : ℤ) * a) (Eq.symm s1a) (by group_words) (by group_words)
  -- 3. calculation
  have s3 : a ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * a ^ (2 : ℤ) := by
    calc a ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = a * (a * b) ^ (-2 : ℤ) * a := LeanBridges.Groups.multiplied_equation a (1 : G) s1c (by group_words) (by group_words)
      _ = (a * b) ^ (2 : ℤ) * a ^ (2 : ℤ) := LeanBridges.Groups.multiplied_equation (a * b * a * b) (b⁻¹ * a⁻¹ * b⁻¹) (Eq.symm s1c) (by group_words) (by group_words)
  -- 4. calculation
  have s4 : b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * b ^ (2 : ℤ) := by
    calc b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = b * (a * b) ^ (-2 : ℤ) * b := LeanBridges.Groups.multiplied_equation (a⁻¹ * b⁻¹ * a ^ (-2 : ℤ)) (b * a * b * a * b) s1c (by group_words) (by group_words)
      _ = (a * b) ^ (2 : ℤ) * b ^ (2 : ℤ) := LeanBridges.Groups.multiplied_equation a⁻¹ (b ^ (2 : ℤ)) (Eq.symm s1c) (by group_words) (by group_words)
  -- 5. join 2, 3, 4
  have s5a : a ^ (2 : ℤ) * b ^ (2 : ℤ) = b ^ (2 : ℤ) * a ^ (2 : ℤ) := s2
  have s5b : a ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * a ^ (2 : ℤ) := s3
  have s5c : b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * b ^ (2 : ℤ) := s4
  exact ⟨s5a, s5b, s5c⟩

end Parley.Proofs.Annals.UnitConjecture.XyzCommute
