module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Reasoning

/-! Written from tests/elaborator/an-obtained-letter-above-zero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnObtainedLetterAboveZero.AnObtainedLetterAboveZero

theorem an_obtained_letter_above_zero (j : ℝ) (hH2 : ∃ N : ℤ, 0 < N ∧ (N : ℝ) ^ 2 < j) (hH3 : ∀ N : ℤ, 0 < N → (N : ℝ) ^ 2 < j → (N : ℝ) ≤ j) :
    0 < j := by
  -- 1. obtain N from H2
  obtain ⟨N, s1a, s1b⟩ := hH2
  -- 2. instantiate N := N in H3, from 1
  have s2 : (N : ℝ) ^ 2 < j → (N : ℝ) ≤ j := by exact (hH3 N s1a)
  -- 3. mun:modus-ponens P := N² < j, from 1, 2
  have s3 : (N : ℝ) ≤ j := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := (N : ℝ) ^ 2 < j) (Q := (N : ℝ) ≤ j) s2 s1b)
  -- 4. transitivity, from 1, 3
  exact lt_of_lt_of_le (show (N : ℝ) > 0 by exact_mod_cast s1a) s3

end Parley.Tests.Elaborator.AnObtainedLetterAboveZero.AnObtainedLetterAboveZero
