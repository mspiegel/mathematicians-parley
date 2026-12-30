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
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.TypeStar

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.ATimesAShortOne

lemma a_times_a_short_one {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (s : ℤ) (hH4 : s ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (t : ℤ) (hH5 : t ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) :
    (∃ i : ℤ, ∃ j : ℤ, ∃ k : ℤ, ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), ∃ n ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a * a ^ s * b ^ t = a ^ (2 * i) * b ^ (2 * j) * (a * b) ^ (2 * k) * a ^ m * b ^ n) := by
  -- 1. inspection
  have s1 : (0 : ℤ) ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
  -- 2. inspection
  have s2 : (1 : ℤ) ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
  -- 3. inspection, from H4
  have s3 : s = 0 ∨ s = 1 := by (have hyp := hH4; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)
  -- 4. cases, from 3
  rcases s3 with hC1 | hC2
  · skip
    -- 4.1. calculation
    have s4_1 : a * a ^ s * b ^ t = a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (1 : ℤ) * b ^ t := by
      calc a * a ^ s * b ^ t = a * a ^ (0 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => a * a ^ u * b ^ t) hC1; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = a ^ (2 * 0 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (1 : ℤ) * b ^ t := by group_words
    -- 4.2. exhibit, from H5, 2, 4.1
    exact ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ), s2, t, hH5, s4_1⟩
  · skip
    -- 4.3. calculation
    have s4_3 : a * a ^ s * b ^ t = a ^ (2 * 1 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ t := by
      calc a * a ^ s * b ^ t = a * a ^ (1 : ℤ) * b ^ t := by (have hyp := congrArg (fun u : ℤ => a * a ^ u * b ^ t) hC2; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = a ^ (2 * 1 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ t := by
            refine (show a * a ^ (1 : ℤ) * b ^ t = a ^ (2 * 1 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ t ↔ a * a ^ (1 : ℤ) * b ^ t = a ^ (2 : ℤ) * b ^ (2 * 0 : ℤ) * (a * b) ^ (2 * 0 : ℤ) * a ^ (0 : ℤ) * b ^ t by simp only [mul_one]).mpr ?_
            group_words
    -- 4.4. exhibit, from H5, 1, 4.3
    exact ⟨(1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), s1, t, hH5, s4_3⟩

end Parley.Proofs.Annals.UnitConjecture.ATimesAShortOne
