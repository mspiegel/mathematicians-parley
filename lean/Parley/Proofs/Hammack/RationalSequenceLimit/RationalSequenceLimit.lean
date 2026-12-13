module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Hammack.RationalSequenceLimit.DenominatorPositive

/-! Written from proofs/hammack/rational-sequence-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.RationalSequenceLimit.RationalSequenceLimit

theorem rational_sequence_limit (a : ℤ → ℝ) (hH2 : ∀ n : ℤ, 0 < n → a n = (2 * (n : ℝ) + 1) / (3 * (n : ℝ) - 1)) :
    Filter.Tendsto (fun n : ℤ => (a n : ℝ)) Filter.atTop (nhds (2 / 3)) := by
  have r30_1 : ∀ n : ℤ, 0 < n → 3 * n - 1 > 0 := by intro n h_n; (exact (Parley.Proofs.Hammack.RationalSequenceLimit.DenominatorPositive.denominator_positive (n := n) h_n))
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - 2 / 3) < ε)) := by
    intro ε
    intro hA1
    -- 1. obtain N: thm:archimedean x := ε, from A1
    obtain ⟨N, s1a, s1b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean (x := ε) hA1)
    -- 2. proof
    have s2 : ∀ n : ℤ, 0 < n → n ≥ N → abs (a n - 2 / 3) < ε := by
      intro n hK2
      intro hA2
      -- 2.1. inequalities, from K2
      have s2_1 : n ≥ 1 := by linarith only [hK2]
      -- 2.2. inequalities, from K2
      have s2_2 : n > 0 := by linarith only [hK2]
      -- 2.3. inequalities
      have s2_3 : 3 * n - 1 ≥ 2 := by linarith only [s2_1]
      -- 2.4. inequalities, from 2.3
      have s2_4 : 3 * n - 1 > 0 := by linarith only [s2_3]
      -- 2.5. inequalities
      have s2_5 : 9 * n - 3 ≥ 5 * n + 1 := by linarith only [s2_1]
      -- 2.6. inequalities, from 2.5
      have s2_6 : 5 * n ≤ 9 * n - 3 := by linarith only [s2_5]
      -- 2.7. inequalities
      have s2_7 : 5 * n > 0 := by linarith only [s2_2]
      -- 2.8. transitivity, from 2.7, 2.6
      have s2_8 : 9 * n - 3 > 0 := by exact lt_of_lt_of_le s2_7 s2_6
      -- 2.9. inequalities
      have s2_9 : 9 * n - 3 ≠ 0 := ne_of_gt (by linarith only [s2_8])
      -- 2.10. algebra, from H2
      have r86_1 : 3 * n - 1 ≠ 0 := ne_of_gt (by linarith only [s2_4])
      have r86_2 : 9 * n - 3 ≠ 0 := by exact s2_9
      have s2_10 : a n - 2 / 3 = 5 * (1 / (9 * (n : ℝ) - 3)) := by have hz1 : (n : ℝ) * 9 - 3 ≠ 0 := (by rw [show (n : ℝ) * 9 - 3 = 9 * (n : ℝ) - 3 by ring]; exact (by exact_mod_cast r86_2)); have hz2 : 3 * (n : ℝ) - 1 ≠ 0 := (by exact_mod_cast r86_1); linear_combination (norm := (field)) ((3) / (((3 : ℝ)))) * (hH2 n hK2)
      -- 2.11. mun:reciprocal-positive x := 9n − 3, from 2.8
      have s2_11 : 1 / (9 * (n : ℚ) - 3) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := 9 * (n : ℚ) - 3) (by exact_mod_cast s2_8))
      -- 2.12. inequalities
      have r94_1 : 9 * n - 3 ≠ 0 := by exact s2_9
      have s2_12 : 5 * (1 / (9 * (n : ℚ) - 3)) > 0 := by linarith only [s2_11]
      -- 2.13. transitivity, from 2.12, 2.10
      have r100_1 : 9 * n - 3 ≠ 0 := by exact s2_9
      have s2_13 : a n - 2 / 3 > 0 := by exact LT.lt.trans_eq (show 5 * (1 / (9 * (n : ℝ) - 3)) > 0 by have h := (Rat.cast_lt (K := ℝ)).mpr s2_12; simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h; exact h) s2_10.symm
      -- 2.14. inequalities
      have s2_14 : a n > 2 / 3 := by linarith only [s2_13]
      -- 2.15. inequalities
      have s2_15 : 2 / 3 - ε < 2 / 3 := by linarith only [hA1]
      -- 2.16. transitivity, from 2.15, 2.14
      have s2_16 : 2 / 3 - ε < a n := by exact lt_trans s2_15 s2_14
      -- 2.17. mun:reciprocal-order x := 5n, y := 9n − 3, from 2.6
      have r121_1 : 5 * n > 0 := by exact s2_7
      have r121_2 : 9 * n - 3 > 0 := by exact s2_8
      have s2_17 : 1 / (9 * (n : ℚ) - 3) ≤ 1 / (5 * (n : ℚ)) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := 5 * (n : ℚ)) (by exact_mod_cast r121_1) (y := 9 * (n : ℚ) - 3) (by exact_mod_cast r121_2))).mp (by exact_mod_cast s2_6)
      -- 2.18. inequalities
      have r126_1 : 9 * n - 3 ≠ 0 := by exact s2_9
      have s2_18 : 5 * (1 / (9 * (n : ℚ) - 3)) ≤ 5 * (1 / (5 * (n : ℚ))) := by linarith only [s2_17]
      -- 2.19. algebra
      have s2_19 : 5 * (1 / (5 * (n : ℚ))) = 1 / (n : ℚ) := by have hz1 : (n : ℚ) ≠ 0 := (by positivity); field
      -- 2.20. mun:reciprocal-order x := N, y := n, from A2
      have r135_1 : N > 0 := by linarith only [s1a]
      have r135_2 : n > 0 := by exact s2_2
      have s2_20 : 1 / (n : ℚ) ≤ 1 / (N : ℚ) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (N : ℚ)) (by exact_mod_cast r135_1) (y := (n : ℚ)) (by exact_mod_cast r135_2))).mp (by exact_mod_cast ge_iff_le.mp hA2)
      -- 2.21. transitivity, from 2.10, 2.18, 2.19, 2.20, 1
      have r140_1 : 9 * n - 3 ≠ 0 := by exact s2_9
      have s2_21 : a n - 2 / 3 < ε := by exact lt_of_le_of_lt (le_trans (LE.le.trans_eq (Eq.trans_le s2_10 (show 5 * (1 / (9 * (n : ℝ) - 3)) ≤ 5 * (1 / (5 * (n : ℝ))) by have h := (Rat.cast_le (K := ℝ)).mpr s2_18; simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h; exact h)) (show 5 * (1 / (5 * (n : ℝ))) = 1 / (n : ℝ) by have h := (Rat.cast_inj (α := ℝ)).mpr s2_19; simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h; exact h)) (show 1 / (n : ℝ) ≤ 1 / (N : ℝ) by have h := (Rat.cast_le (K := ℝ)).mpr s2_20; simp only [Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at h; exact h)) s1b
      -- 2.22. inequalities
      have s2_22 : a n < 2 / 3 + ε := by linarith only [s2_21]
      -- 2.23. join 2.16, 2.22
      have s2_23 : 2 / 3 - ε < a n ∧ a n < 2 / 3 + ε := ⟨s2_16, s2_22⟩
      -- 2.24. mun:abs-difference-lt x := a(n), c := 2/3, δ := ε, from 2.23
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := a n) (c := (2 / 3 : ℝ)) (δ := ε))).mpr ⟨s2_23.1, s2_23.2⟩
    -- 3. exhibit, from 2
    exact ⟨N, s1a, s2⟩
  -- the suffices line. def:tends-to L := 2/3, from G
  exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := a) (L := (2 / 3 : ℝ)))).mpr hG

end Parley.Proofs.Hammack.RationalSequenceLimit.RationalSequenceLimit
