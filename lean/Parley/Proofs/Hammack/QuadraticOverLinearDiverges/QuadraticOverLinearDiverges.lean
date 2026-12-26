module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Hammack.QuadraticOverLinearDiverges.DenominatorPositive

/-! Written from proofs/hammack/quadratic-over-linear-diverges.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.QuadraticOverLinearDiverges.QuadraticOverLinearDiverges

theorem quadratic_over_linear_diverges (a : ℤ → ℝ) (hH2 : ∀ n : ℤ, 0 < n → a n = (2 * (n : ℝ) ^ 2 + 1) / (3 * (n : ℝ) - 1)) :
    (∀ M : ℝ, ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n > N → a n > M)) := by
  have r27_1 : ∀ n : ℤ, 0 < n → 3 * n - 1 > 0 := by intro n h_n; (exact (Parley.Proofs.Hammack.QuadraticOverLinearDiverges.DenominatorPositive.denominator_positive (n := n) h_n))
  -- the theorem. proof
  intro M
  -- 1. obtain N: thm:archimedean-natural x := 3M
  obtain ⟨N, s1a, s1b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean_natural (x := 3 * M))
  -- 2. proof
  have s2 : ∀ n : ℤ, 0 < n → n > N → a n > M := by
    intro n hK2
    intro hA1
    -- 2.1. inequalities, from K2
    have s2_1 : n ≥ 1 := by linarith only [hK2]
    -- 2.2. inequalities, from K2
    have s2_2 : n > 0 := by linarith only [hK2]
    -- 2.3. inequalities
    have s2_3 : 3 * n - 1 ≥ 2 := by linarith only [s2_1]
    -- 2.4. inequalities, from 2.3
    have s2_4 : 3 * n - 1 > 0 := by linarith only [s2_3]
    -- 2.5. inequalities
    have s2_5 : 3 * n - 1 ≠ 0 := ne_of_gt (by linarith only [s2_4])
    -- 2.6. inequalities
    have s2_6 : (n : ℚ) ^ 2 - (n : ℚ) / 3 < (n : ℚ) ^ 2 := by linarith only [(show (n : ℚ) > 0 by exact_mod_cast s2_2)]
    -- 2.7. mun:square-nonneg x := n
    have s2_7 : n ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := n))
    -- 2.8. inequalities, from 2.7
    have s2_8 : 0 < n ^ 2 + 1 := by linarith only [s2_7]
    -- 2.9. inequalities
    have s2_9 : n ^ 2 < 2 * n ^ 2 + 1 := by linarith only [s2_8]
    -- 2.10. calculation
    have r80_1 : 3 * n - 1 ≠ 0 := by exact s2_5
    have s2_10 : (3 * (n : ℝ) - 1) * ((n : ℝ) / 3) < (3 * (n : ℝ) - 1) * a n := by
      calc (3 * (n : ℝ) - 1) * ((n : ℝ) / 3) = (n : ℝ) ^ 2 - (n : ℝ) / 3 := by ring1
        _ < (n : ℝ) ^ 2 := (show (n : ℝ) ^ 2 - (n : ℝ) / 3 < (n : ℝ) ^ 2 by have hyp := (Rat.cast_lt (K := ℝ)).mpr s2_6; simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp)
        _ < 2 * (n : ℝ) ^ 2 + 1 := by exact_mod_cast s2_9
        _ = (3 * (n : ℝ) - 1) * a n := by have hz1 : (n : ℝ) * 3 - 1 ≠ 0 := (by rw [show (n : ℝ) * 3 - 1 = 3 * (n : ℝ) - 1 by ring]; exact (by exact_mod_cast r80_1)); linear_combination (norm := (field)) (-(3 * (n : ℝ)) + 1) * (hH2 n hK2)
    -- 2.11. mun:less-scaled x := n/3, y := a(n), c := 3n − 1, from 2.4, 2.10
    have s2_11 : (n : ℝ) / 3 < a n := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (n : ℝ) / 3) (y := a n) (c := 3 * (n : ℝ) - 1) (by exact_mod_cast s2_4))).mpr s2_10
    -- 2.12. transitivity, from 1, A1
    have s2_12 : 3 * M < (n : ℝ) := by exact lt_trans s1b (show (n : ℝ) > (N : ℝ) by exact_mod_cast hA1)
    -- 2.13. inequalities
    have s2_13 : M < (n : ℝ) / 3 := by linarith only [s2_12]
    -- 2.14. transitivity, from 2.13, 2.11
    exact lt_trans s2_13 s2_11
  -- 3. exhibit, from 2
  exact ⟨N, s1a, s2⟩

end Parley.Proofs.Hammack.QuadraticOverLinearDiverges.QuadraticOverLinearDiverges
