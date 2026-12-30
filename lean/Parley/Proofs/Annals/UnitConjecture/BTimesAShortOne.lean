module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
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
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.TypeStar
public import Parley.Proofs.Annals.UnitConjecture.TurnedRound
public import Parley.Proofs.Annals.UnitConjecture.XyzCommute

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.BTimesAShortOne

lemma b_times_a_short_one {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (hH4 : b⁻¹ * a ^ (2 : ℤ) * b = a ^ (-2 : ℤ)) (hH5 : a⁻¹ * b ^ (2 : ℤ) * a = b ^ (-2 : ℤ)) (s : ℤ) (hH6 : s ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (t : ℤ) (hH7 : t ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) :
    (∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), b * a ^ s * b ^ t = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n) := by
  -- 1. inspection
  have s1 : (0 : ℤ) ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
  -- 2. inspection
  have s2 : (1 : ℤ) ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
  -- 3. lem:turned-round, from H2, H3, H4, H5
  have s3a : a * b ^ (2 : ℤ) = b ^ (-2 : ℤ) * a := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).1
  have s3b : b * a ^ (2 : ℤ) = a ^ (-2 : ℤ) * b := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.1
  have s3c : a * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * a := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.2.1
  have s3d : b * (a * b) ^ (2 : ℤ) = (a * b) ^ (-2 : ℤ) * b := by exact (Parley.Proofs.Annals.UnitConjecture.TurnedRound.turned_round (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.2.2
  -- 4. lem:xyz-commute, from H2, H3, H4, H5
  have s4a : a ^ (2 : ℤ) * b ^ (2 : ℤ) = b ^ (2 : ℤ) * a ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.XyzCommute.xyz_commute (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).1
  have s4b : a ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * a ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.XyzCommute.xyz_commute (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.1
  have s4c : b ^ (2 : ℤ) * (a * b) ^ (2 : ℤ) = (a * b) ^ (2 : ℤ) * b ^ (2 : ℤ) := by exact (Parley.Proofs.Annals.UnitConjecture.XyzCommute.xyz_commute (G := G) (a := a) (Set.mem_univ _) (b := b) (Set.mem_univ _) hH4 hH5).2.2
  -- 5. inspection, from H6
  have s5 : s = 0 ∨ s = 1 := by (have hyp := hH6; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)
  -- 6. inspection, from H7
  have s6 : t = 0 ∨ t = 1 := by (have hyp := hH7; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)
  -- 7. cases, from 5
  rcases s5 with hC1 | hC4
  · skip
    -- 7.1. cases, from 6
    rcases s6 with hC2 | hC3
    · skip
      -- 7.1.1. calculation
      have s7_1_1 : b * a ^ s * b ^ t = a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (1 : ℤ) := by
        calc b * a ^ s * b ^ t = b * a ^ (0 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => b * a ^ u * b ^ t) hC1; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = b * a ^ (0 : ℤ) * b ^ (0 : ℤ) := by (have hyp := congrArg (fun u : ℤ => b * a ^ (0 : ℤ) * b ^ u) hC2; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (1 : ℤ) := by group_words
      -- 7.1.2. exhibit, from 1, 2, 7.1.1
      exact ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), s1, (1 : ℤ), s2, s7_1_1⟩
    · skip
      -- 7.1.3. calculation
      have s7_1_3 : b * a ^ s * b ^ t = a ^ (2 * 0 : ℤ) * b ^ (2 * 1 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) := by
        calc b * a ^ s * b ^ t = b * a ^ (0 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => b * a ^ u * b ^ t) hC1; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = b * a ^ (0 : ℤ) * b ^ (1 : ℤ) := by (have hyp := congrArg (fun u : ℤ => b * a ^ (0 : ℤ) * b ^ u) hC3; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = a ^ (2 * 0 : ℤ) * b ^ (2 * 1 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) := by
              refine (show b * a ^ (0 : ℤ) * b ^ (1 : ℤ) = a ^ (2 * 0 : ℤ) * b ^ (2 * 1 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) ↔ b * a ^ (0 : ℤ) * b ^ (1 : ℤ) = a ^ (2 * 0 : ℤ) * b ^ (2 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ (0 : ℤ) by simp only [mul_one]).mpr ?_
              group_words
      -- 7.1.4. exhibit, from 1, 7.1.3
      exact ⟨(0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ), s1, (0 : ℤ), s1, s7_1_3⟩
  · skip
    -- 7.2. cases, from 6
    rcases s6 with hC5 | hC6
    · skip
      -- 7.2.1. calculation
      have s7_2_1 : b * a ^ s * b ^ t = a ^ (2 * -1 : ℤ) * b ^ (2 * 1 : ℤ) * (a * b) ^ (2 * -1 : ℤ) * a ^ (1 : ℤ) * b ^ (1 : ℤ) := by
        calc b * a ^ s * b ^ t = b * a ^ (1 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => b * a ^ u * b ^ t) hC4; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = b * a ^ (1 : ℤ) * b ^ (0 : ℤ) := by (have hyp := congrArg (fun u : ℤ => b * a ^ (1 : ℤ) * b ^ u) hC5; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = a ^ (-2 : ℤ) * (a * b) ^ (-2 : ℤ) * a * b⁻¹ := LeanBridges.Groups.multiplied_equation (a ^ (-2 : ℤ)) b⁻¹ s3c (by group_words) (by group_words)
          _ = a ^ (-2 : ℤ) * (a * b) ^ (-2 : ℤ) * b ^ (2 : ℤ) * a * b := LeanBridges.Groups.multiplied_equation (a ^ (-2 : ℤ) * b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ * b ^ (2 : ℤ)) b⁻¹ (Eq.symm s3a) (by group_words) (by group_words)
          _ = a ^ (2 * -1 : ℤ) * b ^ (2 * 1 : ℤ) * (a * b) ^ (2 * -1 : ℤ) * a ^ (1 : ℤ) * b ^ (1 : ℤ) := by
              refine (show a ^ (-2 : ℤ) * (a * b) ^ (-2 : ℤ) * b ^ (2 : ℤ) * a * b = a ^ (2 * -1 : ℤ) * b ^ (2 * 1 : ℤ) * (a * b) ^ (2 * -1 : ℤ) * a ^ (1 : ℤ) * b ^ (1 : ℤ) ↔ a ^ (-2 : ℤ) * (a * b) ^ (-2 : ℤ) * b ^ (2 : ℤ) * a * b = a ^ (2 * -1 : ℤ) * b ^ (2 : ℤ) * (a * b) ^ (2 * -1 : ℤ) * a ^ (1 : ℤ) * b ^ (1 : ℤ) by simp only [mul_one]).mpr ?_
              exact LeanBridges.Groups.multiplied_equation (a ^ (-2 : ℤ) * b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹) (b⁻¹ * a⁻¹) s4c (by group_words) (by group_words)
      -- 7.2.2. exhibit, from 2, 7.2.1
      exact ⟨(-1 : ℤ), (1 : ℤ), (-1 : ℤ), (1 : ℤ), s2, (1 : ℤ), s2, s7_2_1⟩
    · skip
      -- 7.2.3. calculation
      have s7_2_3 : b * a ^ s * b ^ t = a ^ (2 * -1 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * -1 : ℤ) * a ^ (1 : ℤ) * b ^ (0 : ℤ) := by
        calc b * a ^ s * b ^ t = b * a ^ (1 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => b * a ^ u * b ^ t) hC4; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = b * a ^ (1 : ℤ) * b ^ (1 : ℤ) := by (have hyp := congrArg (fun u : ℤ => b * a ^ (1 : ℤ) * b ^ u) hC6; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = a ^ (2 * -1 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * -1 : ℤ) * a ^ (1 : ℤ) * b ^ (0 : ℤ) := LeanBridges.Groups.multiplied_equation (a ^ (-2 : ℤ)) (1 : G) s3c (by group_words) (by group_words)
      -- 7.2.4. exhibit, from 1, 2, 7.2.3
      exact ⟨(-1 : ℤ), (0 : ℤ), (-1 : ℤ), (1 : ℤ), s2, (0 : ℤ), s1, s7_2_3⟩

end Parley.Proofs.Annals.UnitConjecture.BTimesAShortOne
