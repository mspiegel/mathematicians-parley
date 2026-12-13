module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/inverse-square-has-no-limit.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.InverseSquareHasNoLimit.InverseSquareHasNoLimit

theorem inverse_square_has_no_limit (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (hH2 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), f x = 1 / x ^ 2) :
    ¬ (∃ L : ℝ, Filter.Tendsto f (nhdsWithin 0 (((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) \ {0})) (nhds L)) := by
  have r19_1 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), x ≠ 0 := by
    intro x h_x
    have hI : x ≠ 0 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (0 : ℝ)) (u := x))).mp h_x).2)
    exact hI
  -- the theorem. contradiction
  intro hS
  -- 1. obtain L from S
  obtain ⟨L, s1⟩ := hS
  -- 2. def:limit-at D := ℝ ∖ {0}, c := 0, from 1
  have r29_1 : (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := (Set.univ : Set ℝ)) (Y := ({(0 : ℝ)} : Set ℝ)))
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), x ≠ 0 ∧ abs x < δ → abs (f x - L) < ε)) := by simpa only [sub_zero] using ((Parley.Items.Stdlib.Calculus.def_limit_at (f := f) (D := (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) r29_1 (c := (0 : ℝ)) (L := L))).mp s1
  -- 3. instantiate ε := 1 in line 2
  have r33_1 : (0 : ℤ) < 1 := by norm_num
  have s3 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), x ≠ 0 ∧ abs x < δ → abs (f x - L) < 1) := by exact (s2 (1 : ℝ) (by norm_num))
  -- 4. obtain p from line 3
  obtain ⟨p, ⟨s4a, s4b⟩⟩ := s3
  -- 5. inequalities
  have s5 : p ≠ 0 := ne_of_gt (by linarith only [s4a])
  -- 6. mun:quotient-positive x := 2, y := p, from 4
  have s6 : 2 / p > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := (2 : ℝ)) (y := p) (by norm_num) s4a)
  -- 7. obtain m: thm:archimedean-natural x := 2/p, from 5
  obtain ⟨m, s7a, s7b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean_natural (x := 2 / p))
  -- 8. inequalities
  have s8 : p > p / 2 := by linarith only [s4a]
  -- 9. inequalities, from 7
  have s9 : m ≥ 1 := by linarith only [s7a]
  -- 10. proof
  have s10 : ∀ j : ℤ, 0 < j → j ≥ m → abs ((j : ℝ) ^ 2 - L) < 1 := by
    intro j hK1
    intro hA1
    -- 10.1. inequalities, from K1
    have s10_1 : j > 0 := by linarith only [hK1]
    -- 10.2. inequalities, from 7
    have s10_2 : m > 0 := by linarith only [s7a]
    -- 10.3. mun:reciprocal-order x := m, y := j, from A1
    have r72_1 : m > 0 := by exact s10_2
    have r72_2 : j > 0 := by exact s10_1
    have s10_3 : 1 / (j : ℚ) ≤ 1 / (m : ℚ) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (m : ℚ)) (by exact_mod_cast r72_1) (y := (j : ℚ)) (by exact_mod_cast r72_2))).mp (by exact_mod_cast ge_iff_le.mp hA1)
    -- 10.4. inequalities
    have r77_1 : p ≠ 0 := by exact s5
    have s10_4 : (m : ℝ) ≥ 2 / p := by linarith only [s7b]
    -- 10.5. mun:reciprocal-order x := 2/p, y := m, from 10.4
    have r83_1 : p ≠ 0 := by exact s5
    have r83_2 : 2 / p > 0 := by exact s6
    have r83_3 : m > 0 := by exact s10_2
    have s10_5 : 1 / (m : ℝ) ≤ 1 / (2 / p) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := 2 / p) r83_2 (y := (m : ℝ)) (by exact_mod_cast r83_3))).mp s10_4
    -- 10.6. algebra
    have r89_1 : p ≠ 0 := by exact s5
    have s10_6 : 1 / (2 / p) = p / 2 := by have hz1 : p ≠ 0 := r89_1; field
    -- 10.7. transitivity, from 10.3, 10.5, 10.6, 8
    have r93_1 : p ≠ 0 := by exact s5
    have s10_7 : 1 / (j : ℝ) < p := by exact lt_of_le_of_lt (LE.le.trans_eq (le_trans (show 1 / (j : ℝ) ≤ 1 / (m : ℝ) by have h := (Rat.cast_le (K := ℝ)).mpr s10_3; simp only [Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at h; exact h) s10_5) s10_6) s8
    set t : ℝ := 1 / (j : ℝ) with hD1
    -- 10.8. mun:reciprocal-positive x := j, from D1, 10.1
    have s10_8 : t > 0 := by
      simp only [hD1] at ⊢
      push_cast at ⊢
      (have h := (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (j : ℝ)) (by exact_mod_cast s10_1)); push_cast at h; exact h)
    -- 10.9. inequalities
    have s10_9 : t ≠ 0 := ne_of_gt (by linarith only [s10_8])
    -- 10.10. mun:remove-member u := t, from 10.9
    have s10_10 : t ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (0 : ℝ)) (u := t))).mpr ⟨Set.mem_univ _, s10_9⟩
    -- 10.11. def:abs x := t
    have r112_1 : t ≥ 0 := by linarith only [s10_8]
    have s10_11 : abs t = t := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := t)) r112_1
    -- 10.12. transitivity, from D1, 10.7
    have s10_12 : t < p := by exact Eq.trans_lt hD1 s10_7
    -- 10.13. transitivity, from 10.11, 10.12
    have s10_13 : abs t < p := by exact Eq.trans_lt s10_11 s10_12
    -- 10.14. instantiate x := t in line 4, from 10.9, 10.10, 10.13
    have s10_14 : abs (f t - L) < 1 := by exact (s4b t s10_10 ⟨s10_9, s10_13⟩)
    -- 10.15. instantiate x := t in H2, from 10.10
    have r125_1 : t > 0 := by exact s10_8
    have s10_15 : f t = 1 / t ^ 2 := by exact (hH2 t s10_10)
    -- 10.16. algebra, from D1
    have s10_16 : t * (j : ℝ) = 1 := by
      simp only [hD1] at ⊢
      push_cast at ⊢
      have hz1 : (j : ℝ) ≠ 0 := (by positivity); field
    set T : ℝ := t ^ 2 with hD2
    -- 10.17. mun:square-positive x := t, from D2, 10.9
    have s10_17 : T > 0 := by
      simp only [hD2] at ⊢
      exact (Parley.Items.Stdlib.Numbers.mun_square_positive (x := t) s10_9)
    -- 10.18. algebra, from D2, 10.16
    have s10_18 : (j : ℝ) ^ 2 * T = 1 := by
      simp only [hD2] at ⊢
      push_cast at ⊢
      linear_combination ((j : ℝ) * t + 1) * s10_16
    -- 10.19. algebra, from 10.18
    have r142_1 : T ≠ 0 := ne_of_gt (by linarith only [s10_17])
    have s10_19 : 1 / T = (j : ℝ) ^ 2 := by have hz1 : T ≠ 0 := r142_1; linear_combination (norm := (field)) ((-1) / ((T))) * s10_18
    -- 10.20. substitute t² = T (D2) into line 10.15
    have r146_1 : T > 0 := by exact s10_17
    have s10_20 : f t = 1 / T := Eq.subst (motive := (fun u : ℝ => f t = 1 / u)) hD2.symm s10_15
    -- 10.21. transitivity, from 10.20, 10.19
    have s10_21 : f t = (j : ℝ) ^ 2 := by exact Eq.trans s10_20 s10_19
    -- 10.22. substitute f(t) = j² (line 10.21) into line 10.14
    exact Eq.subst (motive := (fun u : ℝ => abs (u - L) < 1)) s10_21 s10_14
  -- 11. instantiate j := m in line 10
  have r156_1 : m ≥ m := by linarith
  have s11 : abs ((m : ℝ) ^ 2 - L) < 1 := by exact (s10 m s7a r156_1)
  -- 12. instantiate j := m + 1 in line 10
  have r160_1 : m + 1 ≥ m := by linarith
  have s12 : abs (((m : ℝ) + 1) ^ 2 - L) < 1 := by exact_mod_cast (s10 (m + 1) (add_pos (s7a) (by norm_num)) r160_1)
  -- 13. mun:abs-difference-lt x := m², c := L, δ := 1, from 11
  have s13 : L - 1 < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 < L + 1 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := (m : ℝ) ^ 2) (c := L) (δ := (1 : ℝ)))).mp s11).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := (m : ℝ) ^ 2) (c := L) (δ := (1 : ℝ)))).mp s11).2⟩
  -- 14. mun:abs-difference-lt x := (m + 1)², c := L, δ := 1, from 12
  have s14 : L - 1 < ((m : ℝ) + 1) ^ 2 ∧ ((m : ℝ) + 1) ^ 2 < L + 1 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := ((m : ℝ) + 1) ^ 2) (c := L) (δ := (1 : ℝ)))).mp s12).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := ((m : ℝ) + 1) ^ 2) (c := L) (δ := (1 : ℝ)))).mp s12).2⟩
  -- 15. inequalities, from 13, 14
  have s15 : L - 1 + ((m : ℝ) + 1) ^ 2 < (m : ℝ) ^ 2 + (L + 1) := by linarith only [s13.1, s14.2]
  -- 16. inequalities
  have s16 : (m + 1) ^ 2 - m ^ 2 < 2 := by exact_mod_cast (show ((m : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2 < 2 by linarith only [s15])
  -- 17. algebra
  have s17 : (m + 1) ^ 2 - m ^ 2 = 2 * m + 1 := by ring1
  -- 18. inequalities
  have s18 : 2 * m + 1 ≥ 3 := by linarith only [s9]
  -- 19. transitivity, from 17, 18
  have s19 : (m + 1) ^ 2 - m ^ 2 ≥ 3 := by exact LE.le.trans_eq s18 s17.symm
  -- 20. inequalities, from 19
  have s20 : ¬ (m + 1) ^ 2 - m ^ 2 < 2 := by linarith only [s19]
  exact s20 s16

end Parley.Proofs.Hammack.InverseSquareHasNoLimit.InverseSquareHasNoLimit
