module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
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
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Setmm.LimitLemmas.ScaledSmall

/-! Written from proofs/setmm/a-over-n-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.AOverNLimit.AOverNTendsToZero

theorem a_over_n_tends_to_zero (A : ℝ) :
    Filter.Tendsto (fun n : ℤ => (A / (n : ℝ) : ℝ)) Filter.atTop (nhds 0) := by
  -- 1. mun:abs-nonneg x := A
  have s1 : abs A ≥ 0 := by
    have hI : abs A ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (A : ℂ))))
    exact hI
  -- 2. inequalities, from 1
  have s2 : abs A + 1 > 0 := by linarith only [s1]
  -- 3. inequalities
  have s3 : 2 * (abs A + 1) > 0 := by linarith only [s2]
  -- 4. proof
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (A / (n : ℝ)) < ε)) := by
    intro ε
    intro hA1
    -- 4.1. mun:quotient-positive x := ε, y := 2·(|A| + 1), from A1, 3
    have s4_1 : ε / (2 * (abs A + 1)) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := 2 * (abs A + 1)) hA1 s3)
    -- 4.2. obtain N: thm:archimedean x := ε/(2·(|A| + 1)), from 4.1
    have r38_1 : abs A + 1 > 0 := by exact s2
    obtain ⟨N, s4_2a, s4_2b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean (x := ε / (2 * (abs A + 1))) s4_1)
    -- 4.3. proof
    have s4_3 : ∀ n : ℤ, 0 < n → n ≥ N → abs (A / (n : ℝ)) < ε := by
      intro n hK2
      intro hA2
      -- 4.3.1. mun:reciprocal-order x := N, y := n, from A2
      have r47_1 : N > 0 := by linarith only [s4_2a]
      have r47_2 : n > 0 := by linarith only [hK2]
      have s4_3_1 : 1 / (n : ℚ) ≤ 1 / (N : ℚ) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (N : ℚ)) (by exact_mod_cast r47_1) (y := (n : ℚ)) (by exact_mod_cast r47_2))).mp (by exact_mod_cast ge_iff_le.mp hA2)
      -- 4.3.2. transitivity, from 4.3.1, 4.2
      have r52_1 : 2 * (abs A + 1) ≠ 0 := ne_of_gt (by linarith only [s3])
      have s4_3_2 : 1 / (n : ℝ) < ε / (2 * (abs A + 1)) := by exact lt_of_le_of_lt (show 1 / (n : ℝ) ≤ 1 / (N : ℝ) by have h := (Rat.cast_le (K := ℝ)).mpr s4_3_1; simp only [Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at h; exact h) s4_2b
      -- 4.3.3. mun:reciprocal-positive x := n
      have r56_1 : n > 0 := by linarith only [hK2]
      have s4_3_3 : 1 / (n : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (n : ℚ)) (by exact_mod_cast r56_1))
      -- 4.3.4. inequalities
      have s4_3_4 : 1 / (n : ℚ) ≥ 0 := by linarith only [s4_3_3]
      -- 4.3.5. substitute
      have r65_1 : abs A + 1 > 0 := by exact s2
      have s4_3_5 : abs (1 / (n : ℝ)) < ε / (2 * (abs A + 1)) := by
        have c1 : 1 / (n : ℚ) = abs (1 / (n : ℚ)) := by exact ((Parley.Items.Stdlib.Numbers.def_abs_1 (x := 1 / (n : ℚ))) s4_3_4).symm
        have row1 : abs (1 / (n : ℝ)) < ε / (2 * (abs A + 1)) := by
          have e_w : 1 / (n : ℝ) = abs (1 / (n : ℝ)) := by have h := congrArg (fun x : ℚ => (x : ℝ)) c1; push_cast at h; linear_combination h
          exact Eq.subst (motive := (fun t : ℝ => t < ε / (2 * (abs A + 1)))) e_w s4_3_2
        exact row1
      -- 4.3.6. lem:scaled-small C := A, u := 1/n, from A1, 4.3.5
      have s4_3_6 : abs (A * (1 / (n : ℝ))) < ε := by exact (Parley.Proofs.Setmm.LimitLemmas.ScaledSmall.scaled_small (C := A) (u := 1 / (n : ℝ)) (ε := ε) hA1 s4_3_5)
      -- 4.3.7. substitute
      have c1 : A * (1 / (n : ℝ)) = A / (n : ℝ) := by have hz1 : (n : ℝ) ≠ 0 := (by positivity); field
      have row1 : abs (A / (n : ℝ)) < ε := Eq.subst (motive := (fun t : ℝ => abs t < ε)) c1 s4_3_6
      exact row1
    -- 4.4. exhibit, from 4.3
    exact ⟨N, s4_2a, s4_3⟩
  -- 5. def:tends-to L := 0, from 4
  exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := (fun n : ℤ => A / (n : ℝ))) (L := (0 : ℝ)))).mpr (by simpa only [sub_zero] using s4)

end Parley.Proofs.Setmm.AOverNLimit.AOverNTendsToZero
