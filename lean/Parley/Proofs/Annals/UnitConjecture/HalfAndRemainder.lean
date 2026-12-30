module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import Parley.Proofs.Annals.UnitConjecture.AnOddNumberIsNotZero

/-! Written from proofs/annals/unit-conjecture.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder

lemma half_and_remainder (i : ℤ) (p : ℤ) (s : ℤ) (hH3 : s ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (u : ℤ) (hH4 : u ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (hH5 : 2 * i + s = 2 * p + u) :
    i = p ∧ s = u := by
  -- 1. inspection, from H3
  have s1 : s = 0 ∨ s = 1 := by (have hyp := hH3; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)
  -- 2. inspection, from H4
  have s2 : u = 0 ∨ u = 1 := by (have hyp := hH4; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp; tauto)
  -- 3. cases, from 1
  have s3 : s = u := by
    rcases s1 with hC1 | hC4
    · skip
      -- 3.1. cases, from 2
      rcases s2 with hC2 | hC3
      · skip
        -- 3.1.1. substitute 0 = u (C2) into C1
        exact Eq.subst (motive := (fun t : ℤ => s = t)) hC2.symm hC1
      · skip
        -- 3.1.2. algebra, from C1, C3, H5
        have s3_1_2 : 2 * (p - i) + 1 = 0 := by linear_combination hC1 + (-1) * hC3 + (-1) * hH5
        -- 3.1.3. lem:an-odd-number-is-not-zero
        have s3_1_3 : 2 * (p - i) + 1 ≠ 0 := by exact (Parley.Proofs.Annals.UnitConjecture.AnOddNumberIsNotZero.an_odd_number_is_not_zero (k := p - i))
        exact absurd s3_1_2 s3_1_3
    · skip
      -- 3.2. cases, from 2
      rcases s2 with hC5 | hC6
      · skip
        -- 3.2.1. algebra, from C4, C5, H5
        have s3_2_1 : 2 * (i - p) + 1 = 0 := by linear_combination (-1) * hC4 + hC5 + hH5
        -- 3.2.2. lem:an-odd-number-is-not-zero
        have s3_2_2 : 2 * (i - p) + 1 ≠ 0 := by exact (Parley.Proofs.Annals.UnitConjecture.AnOddNumberIsNotZero.an_odd_number_is_not_zero (k := i - p))
        exact absurd s3_2_1 s3_2_2
      · skip
        -- 3.2.3. substitute 1 = u (C6) into C4
        exact Eq.subst (motive := (fun t : ℤ => s = t)) hC6.symm hC4
  -- 4. algebra, from H5, 3
  have s4 : i = p := by qify at *; linear_combination ((1 / 2 : ℚ)) * hH5 + (-(1 / 2 : ℚ)) * s3
  -- 5. join 3, 4
  have s5a : i = p := s4
  have s5b : s = u := s3
  exact ⟨s5a, s5b⟩

end Parley.Proofs.Annals.UnitConjecture.HalfAndRemainder
