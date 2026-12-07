module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/rational-function-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.RationalFunctionLimit.RationalFunctionLimit

theorem rational_function_limit (a : ℤ → ℝ) (hH2 : ∀ n : ℤ, 0 < n → a n = (5 * (n : ℝ) ^ 2 + (n : ℝ) + 1) / (4 * (n : ℝ) ^ 2 + 2)) :
    Filter.Tendsto (fun n : ℤ => (a n : ℝ)) Filter.atTop (nhds (5 / 4)) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - 5 / 4) < ε)) := by
    intro ε
    intro hA1
    -- 1. obtain N: thm:archimedean x := ε, from A1
    obtain ⟨N, s1a, s1b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean (x := ε) hA1)
    -- 2. proof
    have s2 : ∀ n : ℤ, 0 < n → n ≥ N → abs (a n - 5 / 4) < ε := by
      intro n hK2
      intro hA2
      -- 2.1. inequalities, from K2
      have s2_1 : n > 0 := by linarith only [hK2]
      -- 2.2. inequalities, from K2
      have s2_2 : n ≥ 1 := by linarith only [hK2]
      -- 2.3. mun:square-positive x := n
      have r41_1 : n ≠ 0 := ne_of_gt (by linarith only [s2_1])
      have s2_3 : n ^ 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_positive (x := n) r41_1)
      -- 2.4. inequalities
      have s2_4 : 4 * n ^ 2 > 0 := by linarith only [s2_3]
      -- 2.5. inequalities, from 2.4
      have s2_5 : 4 * n ^ 2 + 2 > 0 := by linarith only [s2_4]
      -- 2.6. inequalities
      have s2_6 : 8 * n ^ 2 + 4 > 0 := by linarith only [s2_5]
      -- 2.7. mun:product-positive x := n, y := 8n² + 4, from 2.1, 2.6
      have s2_7 : n * (8 * n ^ 2 + 4) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := n) (y := 8 * n ^ 2 + 4) s2_1 s2_6)
      -- 2.8. algebra, from H2
      have s2_8 : a n - 5 / 4 = (2 * (n : ℝ) - 3) / (8 * (n : ℝ) ^ 2 + 4) := by have hz1 : (n : ℝ) ^ 2 * 8 + 4 ≠ 0 := (by positivity); have hz2 : 4 * (n : ℝ) ^ 2 + 2 ≠ 0 := (by positivity); linear_combination (norm := (field)) ((4) / (((4 : ℝ)))) * (hH2 n hK2)
      -- 2.9. algebra
      have s2_9 : 1 / (n : ℚ) - (2 * (n : ℚ) - 3) / (8 * (n : ℚ) ^ 2 + 4) = (6 * (n : ℚ) ^ 2 + 3 * (n : ℚ) + 4) / ((n : ℚ) * (8 * (n : ℚ) ^ 2 + 4)) := by have hz1 : (n : ℚ) ≠ 0 := (by positivity); have hz2 : (n : ℚ) ^ 2 * 8 + 4 ≠ 0 := (by positivity); field
      -- 2.10. inequalities
      have s2_10 : 6 * n ^ 2 > 0 := by linarith only [s2_3]
      -- 2.11. inequalities
      have s2_11 : 3 * n > 0 := by linarith only [s2_1]
      -- 2.12. inequalities, from 2.10, 2.11
      have s2_12 : 6 * n ^ 2 + 3 * n + 4 > 0 := by linarith only [s2_10, s2_11]
      -- 2.13. mun:quotient-positive x := 6n² + 3n + 4, y := n·(8n² + 4), from 2.7, 2.12
      have s2_13 : (6 * (n : ℚ) ^ 2 + 3 * (n : ℚ) + 4) / ((n : ℚ) * (8 * (n : ℚ) ^ 2 + 4)) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := 6 * (n : ℚ) ^ 2 + 3 * (n : ℚ) + 4) (y := (n : ℚ) * (8 * (n : ℚ) ^ 2 + 4)) (by exact_mod_cast s2_12) (by exact_mod_cast s2_7))
      -- 2.14. transitivity, from 2.13, 2.9
      have s2_14 : 0 < 1 / (n : ℚ) - (2 * (n : ℚ) - 3) / (8 * (n : ℚ) ^ 2 + 4) := by exact LT.lt.trans_eq s2_13 s2_9.symm
      -- 2.15. inequalities
      have s2_15 : (2 * (n : ℚ) - 3) / (8 * (n : ℚ) ^ 2 + 4) < 1 / (n : ℚ) := by linarith only [s2_14]
      -- 2.16. algebra
      have s2_16 : 1 / (n : ℚ) + (2 * (n : ℚ) - 3) / (8 * (n : ℚ) ^ 2 + 4) = (10 * (n : ℚ) ^ 2 - 3 * (n : ℚ) + 4) / ((n : ℚ) * (8 * (n : ℚ) ^ 2 + 4)) := by have hz1 : (n : ℚ) ≠ 0 := (by positivity); have hz2 : (n : ℚ) ^ 2 * 8 + 4 ≠ 0 := (by positivity); field
      -- 2.17. mun:multiply-le x := 1, y := n, c := n, from 2.2
      have r96_1 : n > 0 := by exact s2_1
      have s2_17 : n * 1 ≤ n * n := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := (1 : ℤ)) (y := n) (c := n) s2_2 r96_1)
      -- 2.18. algebra
      have s2_18 : n * n = n ^ 2 := by ring1
      -- 2.19. transitivity, from 2.17, 2.18
      have s2_19 : n ≤ n ^ 2 := by linarith only [s2_17, s2_18]
      -- 2.20. inequalities
      have s2_20 : 7 * n ^ 2 ≤ 10 * n ^ 2 - 3 * n := by linarith only [s2_19]
      -- 2.21. inequalities
      have s2_21 : 7 * n ^ 2 > 0 := by linarith only [s2_3]
      -- 2.22. transitivity, from 2.21, 2.20
      have s2_22 : 0 < 10 * n ^ 2 - 3 * n := by exact lt_of_lt_of_le s2_21 s2_20
      -- 2.23. mun:quotient-positive x := 10n² − 3n + 4, y := n·(8n² + 4), from 2.7
      have r123_1 : 10 * n ^ 2 - 3 * n + 4 > 0 := by linarith only [s2_22]
      have s2_23 : (10 * (n : ℚ) ^ 2 - 3 * (n : ℚ) + 4) / ((n : ℚ) * (8 * (n : ℚ) ^ 2 + 4)) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := 10 * (n : ℚ) ^ 2 - 3 * (n : ℚ) + 4) (y := (n : ℚ) * (8 * (n : ℚ) ^ 2 + 4)) (by exact_mod_cast r123_1) (by exact_mod_cast s2_7))
      -- 2.24. transitivity, from 2.23, 2.16
      have s2_24 : 0 < 1 / (n : ℚ) + (2 * (n : ℚ) - 3) / (8 * (n : ℚ) ^ 2 + 4) := by exact LT.lt.trans_eq s2_23 s2_16.symm
      -- 2.25. inequalities
      have s2_25 : -(1 / (n : ℚ)) < (2 * (n : ℚ) - 3) / (8 * (n : ℚ) ^ 2 + 4) := by linarith only [s2_24]
      -- 2.26. mun:reciprocal-order x := N, y := n, from A2
      have r136_1 : N > 0 := by linarith only [s1a]
      have r136_2 : n > 0 := by exact s2_1
      have s2_26 : 1 / (n : ℚ) ≤ 1 / (N : ℚ) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (N : ℚ)) (by exact_mod_cast r136_1) (y := (n : ℚ)) (by exact_mod_cast r136_2))).mp (by exact_mod_cast ge_iff_le.mp hA2)
      -- 2.27. transitivity, from 2.26, 1
      have s2_27 : 1 / (n : ℝ) < ε := by exact lt_of_le_of_lt (show 1 / (n : ℝ) ≤ 1 / (N : ℝ) by have h := (Rat.cast_le (K := ℝ)).mpr s2_26; simp only [Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at h; exact h) s1b
      -- 2.28. transitivity, from 2.8, 2.15, 2.27
      have s2_28 : a n - 5 / 4 < ε := by exact lt_trans (Eq.trans_lt s2_8 (show (2 * (n : ℝ) - 3) / (8 * (n : ℝ) ^ 2 + 4) < 1 / (n : ℝ) by have h := (Rat.cast_lt (K := ℝ)).mpr s2_15; simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h; exact h)) s2_27
      -- 2.29. inequalities
      have s2_29 : a n < 5 / 4 + ε := by linarith only [s2_28]
      -- 2.30. inequalities
      have s2_30 : -ε < -(1 / (n : ℝ)) := by linarith only [s2_27]
      -- 2.31. transitivity, from 2.30, 2.25, 2.8
      have s2_31 : -ε < a n - 5 / 4 := by exact LT.lt.trans_eq (lt_trans s2_30 (show -(1 / (n : ℝ)) < (2 * (n : ℝ) - 3) / (8 * (n : ℝ) ^ 2 + 4) by have h := (Rat.cast_lt (K := ℝ)).mpr s2_25; simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_neg, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h; exact h)) s2_8.symm
      -- 2.32. inequalities
      have s2_32 : 5 / 4 - ε < a n := by linarith only [s2_31]
      -- 2.33. join 2.32, 2.29
      have s2_33 : 5 / 4 - ε < a n ∧ a n < 5 / 4 + ε := ⟨s2_32, s2_29⟩
      -- 2.34. mun:abs-difference-lt x := a(n), c := 5/4, δ := ε, from 2.33
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := a n) (c := (5 / 4 : ℝ)) (δ := ε))).mpr ⟨s2_33.1, s2_33.2⟩
    -- 3. exhibit, from 2
    exact ⟨N, s1a, s2⟩
  -- the suffices line. def:tends-to L := 5/4, from G
  exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := a) (L := (5 / 4 : ℝ)))).mpr hG

end Parley.Proofs.Hammack.RationalFunctionLimit.RationalFunctionLimit
