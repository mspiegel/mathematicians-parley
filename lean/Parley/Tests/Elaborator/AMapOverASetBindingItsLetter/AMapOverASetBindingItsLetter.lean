module

public import Batteries.Tactic.Init
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-map-over-a-set-binding-its-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapOverASetBindingItsLetter.AMapOverASetBindingItsLetter

theorem a_map_over_a_set_binding_its_letter (g : ℝ → ℝ) (hD2 : ∀ x : ℝ, x ∈ {x : ℝ | x > 0} → g x = Real.sqrt x) :
    ContinuousOn g {x : ℝ | x > 0} := by
  set D : Set ℝ := {x : ℝ | x > 0} with hD1
  -- 1. mun:set-builder-subset, from D1
  have s1 : D ⊆ (Set.univ : Set ℝ) := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    have hI : {t : ℝ | 0 < t} ⊆ (Set.univ : Set ℝ) := by (have h := ((Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun x : ℝ => 0 < x)) (X := (Set.univ : Set ℝ)))); simp only [Set.mem_univ, true_and] at h; exact h)
    exact hI
  -- 2. proof
  have s2 : ∀ x ∈ D, True := by
    intro x hK1
    -- 2.1. def:set-builder, from D1, K1
    have s2_1 : x > 0 := by
      have hI : 0 < x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℝ => 0 < x)) (X := (Set.univ : Set ℝ)) (u := x))).mp (by simpa only [hD1, Set.mem_ofPred_eq, gt_iff_lt, Set.sep_univ] using hK1)).2)
      exact hI
    -- 2.2. inequalities
    have s2_2 : x ≥ 0 := by linarith only [s2_1]
    -- 2.3. def:sqrt, from 2.1, 2.2
    have s2_3a : Real.sqrt x ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := x) s2_2)
    have s2_3b : Real.sqrt x ^ 2 = x := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := x) s2_2)
    -- 2.4. D2, from K1
    have r43_1 : x > 0 := by exact s2_1
    have s2_4 : g x = Real.sqrt x := by simp (disch := omega) only [hD2 _ hK1]
    -- 2.5. substitute g(x) = √x (line 2.4) into line 2.3
    exact trivial
  -- 3. mun:function-into, from 2
  have s3 : Set.MapsTo g D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 4. proof
  have s4 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)) := by
    intro c hK2
    intro ε
    intro hA1
    -- 4.1. def:set-builder, from D1, K2
    have s4_1 : c > 0 := by
      have hI : 0 < c := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℝ => 0 < x)) (X := (Set.univ : Set ℝ)) (u := c))).mp (by simpa only [hD1, Set.mem_ofPred_eq, gt_iff_lt, Set.sep_univ] using hK2)).2)
      exact hI
    -- 4.2. inequalities
    have s4_2 : c ≥ 0 := by linarith only [s4_1]
    -- 4.3. def:sqrt x := c, from 4.1, 4.2
    have s4_3a : Real.sqrt c ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := c) s4_2)
    have s4_3b : Real.sqrt c ^ 2 = c := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := c) s4_2)
    -- 4.4. contradiction
    have r72_1 : c > 0 := by exact s4_1
    have s4_4 : Real.sqrt c > 0 := by
      by_contra hS1
      -- 4.4.1. inequalities, from S1
      have r77_1 : c > 0 := by exact s4_1
      have s4_4_1 : Real.sqrt c ≤ 0 := by linarith only [hS1]
      -- 4.4.2. inequalities, from 4.3
      have r82_1 : c > 0 := by exact s4_1
      have s4_4_2 : Real.sqrt c ≥ 0 := by linarith only [s4_3a]
      -- 4.4.3. antisymmetry, from 4.4.1, 4.4.2
      have r86_1 : c > 0 := by exact s4_1
      have s4_4_3 : Real.sqrt c = 0 := le_antisymm s4_4_1 s4_4_2
      -- 4.4.4. substitute √c = 0 (line 4.4.3)
      have r91_1 : c > 0 := by exact s4_1
      have s4_4_4 : Real.sqrt c ^ 2 = 0 ^ 2 := congrArg (fun t : ℝ => t ^ 2) s4_4_3
      -- 4.4.5. arithmetic
      have s4_4_5 : (0 ^ 2 : ℤ) = 0 := by norm_num
      -- 4.4.6. calculation
      have s4_4_6 : c = 0 := by
        calc c = Real.sqrt c ^ 2 := s4_3b.symm
          _ = 0 ^ 2 := s4_4_4
          _ = 0 := by (have h := s4_4_5; revert h; norm_num)
      -- 4.4.7. inequalities
      have s4_4_7 : c ≤ 0 := by linarith only [s4_4_6]
      -- 4.4.8. inequalities, from 4.4.7
      have s4_4_8 : ¬ c > 0 := by linarith only [s4_4_7]
      exact s4_4_8 s4_1
    -- 4.5. mun:less-scaled x := 0, y := √c, c := ε, from A1, 4.3, 4.4
    have r113_1 : c > 0 := by exact s4_1
    have s4_5 : ε * 0 < ε * Real.sqrt c := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (0 : ℝ)) (y := Real.sqrt c) (c := ε) hA1)).mp s4_4
    -- 4.6. membership, from 4.3
    have r117_1 : c > 0 := by exact s4_1
    -- 4.7. inequalities, from 4.3, 4.5
    have r121_1 : c > 0 := by exact s4_1
    have s4_7 : ε * Real.sqrt c > 0 := by linarith only [s4_5]
    -- 4.8. proof
    have r125_1 : c > 0 := by exact s4_1
    have s4_8 : ∀ x ∈ D, abs (x - c) < ε * Real.sqrt c → abs (g x - g c) < ε := by
      intro x hK4
      intro hA2
      -- 4.8.1. def:set-builder, from D1, K4
      have s4_8_1 : x > 0 := by
        have hI : 0 < x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℝ => 0 < x)) (X := (Set.univ : Set ℝ)) (u := x))).mp (by simpa only [hD1, Set.mem_ofPred_eq, gt_iff_lt, Set.sep_univ] using hK4)).2)
        exact hI
      -- 4.8.2. inequalities
      have s4_8_2 : x ≥ 0 := by linarith only [s4_8_1]
      -- 4.8.3. def:sqrt, from 4.8.1, 4.8.2
      have s4_8_3a : Real.sqrt x ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := x) s4_8_2)
      have s4_8_3b : Real.sqrt x ^ 2 = x := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := x) s4_8_2)
      -- 4.8.4. membership, from 4.1, 4.8.1
      -- 4.8.5. mun:abs-real x := x − c, from 4.8.4
      -- 4.8.6. membership, from 4.3, 4.8.3
      have r148_1 : c > 0 := by exact s4_1
      have r148_2 : x > 0 := by exact s4_8_1
      -- 4.8.7. mun:abs-real x := √x − √c, from 4.8.6
      have r153_1 : c > 0 := by exact s4_1
      have r153_2 : x > 0 := by exact s4_8_1
      -- 4.8.8. D2, from K4
      have r158_1 : x > 0 := by exact s4_8_1
      have s4_8_8 : g x = Real.sqrt x := by simp (disch := omega) only [hD2 _ hK4]
      -- 4.8.9. D2, from K2
      have r162_1 : c > 0 := by exact s4_1
      have s4_8_9 : g c = Real.sqrt c := by simp (disch := omega) only [hD2 _ hK2]
      -- 4.8.10. algebra, from 4.3, 4.8.3
      have r166_1 : c > 0 := by exact s4_1
      have r166_2 : x > 0 := by exact s4_8_1
      have s4_8_10 : (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) = x - c := by linear_combination (-1) * s4_3b + s4_8_3b
      -- 4.8.11. inequalities, from 4.3, 4.8.3
      have r171_1 : c > 0 := by exact s4_1
      have r171_2 : x > 0 := by exact s4_8_1
      have s4_8_11 : Real.sqrt x + Real.sqrt c ≥ 0 := by linarith only [s4_3a, s4_8_3a]
      -- 4.8.12. mun:abs-nonneg x := √x − √c, from 4.8.6
      have r176_1 : c > 0 := by exact s4_1
      have r176_2 : x > 0 := by exact s4_8_1
      have s4_8_12 : abs (Real.sqrt x - Real.sqrt c) ≥ 0 := by
        have hI : 0 ≤ abs (Real.sqrt x - Real.sqrt c) := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (Real.sqrt x : ℂ) - (Real.sqrt c : ℂ))))
        exact hI
      -- 4.8.13. def:abs x := √x + √c, from 4.8.11
      have r181_1 : c > 0 := by exact s4_1
      have r181_2 : x > 0 := by exact s4_8_1
      have s4_8_13 : abs (Real.sqrt x + Real.sqrt c) = Real.sqrt x + Real.sqrt c := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := Real.sqrt x + Real.sqrt c)) s4_8_11
      -- 4.8.14. substitute (√x − √c)·(√x + √c) = x − c (line 4.8.10)
      have r187_1 : c > 0 := by exact s4_1
      have r187_2 : x > 0 := by exact s4_8_1
      have s4_8_14 : abs (x - c) = abs ((Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c)) := congrArg (fun t : ℝ => abs t) s4_8_10.symm
      -- 4.8.15. mun:abs-product x := √x − √c, y := √x + √c, from 4.8.6
      have r192_1 : c > 0 := by exact s4_1
      have r192_2 : x > 0 := by exact s4_8_1
      have s4_8_15 : abs ((Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c)) = abs (Real.sqrt x - Real.sqrt c) * abs (Real.sqrt x + Real.sqrt c) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := Real.sqrt x - Real.sqrt c) (y := Real.sqrt x + Real.sqrt c))
      -- 4.8.16. substitute |√x + √c| = √x + √c (line 4.8.13)
      have r198_1 : c > 0 := by exact s4_1
      have r198_2 : x > 0 := by exact s4_8_1
      have s4_8_16 : abs (Real.sqrt x - Real.sqrt c) * abs (Real.sqrt x + Real.sqrt c) = abs (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) := congrArg (fun t : ℝ => abs (Real.sqrt x - Real.sqrt c) * t) s4_8_13
      -- 4.8.17. calculation
      have r203_1 : c > 0 := by exact s4_1
      have r203_2 : x > 0 := by exact s4_8_1
      have s4_8_17 : abs (x - c) = abs (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) := by
        calc abs (x - c) = abs ((Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c)) := s4_8_14
          _ = abs (Real.sqrt x - Real.sqrt c) * abs (Real.sqrt x + Real.sqrt c) := s4_8_15
          _ = abs (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) := s4_8_16
      -- 4.8.18. mun:product-nonneg x := |√x − √c|, y := √x, from 4.8.3, 4.8.7, 4.8.12
      have r211_1 : c > 0 := by exact s4_1
      have r211_2 : x > 0 := by exact s4_8_1
      have s4_8_18 : abs (Real.sqrt x - Real.sqrt c) * Real.sqrt x ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := abs (Real.sqrt x - Real.sqrt c)) (y := Real.sqrt x) s4_8_12 s4_8_3a)
      -- 4.8.19. algebra, from 4.3, 4.8.3
      have r216_1 : c > 0 := by exact s4_1
      have r216_2 : x > 0 := by exact s4_8_1
      have s4_8_19 : abs (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) = abs (Real.sqrt x - Real.sqrt c) * Real.sqrt x + Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) := by ring1
      -- 4.8.20. transitivity, from 4.8.17, 4.8.19
      have r221_1 : c > 0 := by exact s4_1
      have r221_2 : x > 0 := by exact s4_8_1
      have s4_8_20 : abs (x - c) = abs (Real.sqrt x - Real.sqrt c) * Real.sqrt x + Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) := by exact Eq.trans s4_8_17 s4_8_19
      -- 4.8.21. inequalities
      have r226_1 : c > 0 := by exact s4_1
      have r226_2 : x > 0 := by exact s4_8_1
      have s4_8_21 : Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) ≤ abs (Real.sqrt x - Real.sqrt c) * Real.sqrt x + Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) := by linarith only [s4_8_18]
      -- 4.8.22. transitivity, from 4.8.21, 4.8.20
      have r236_1 : c > 0 := by exact s4_1
      have r236_2 : x > 0 := by exact s4_8_1
      have s4_8_22 : Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) ≤ abs (x - c) := by exact LE.le.trans_eq s4_8_21 s4_8_20.symm
      -- 4.8.23. algebra, from 4.3
      have r243_1 : c > 0 := by exact s4_1
      have s4_8_23 : ε * Real.sqrt c = Real.sqrt c * ε := by ring1
      -- 4.8.24. transitivity, from 4.8.22, A2, 4.8.23
      have r247_1 : c > 0 := by exact s4_1
      have r247_2 : x > 0 := by exact s4_8_1
      have s4_8_24 : Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) < Real.sqrt c * ε := by exact LT.lt.trans_eq (lt_of_le_of_lt s4_8_22 hA2) s4_8_23
      -- 4.8.25. mun:less-scaled x := |√x − √c|, y := ε, c := √c, from 4.3, 4.4, 4.8.7, 4.8.24
      have r255_1 : c > 0 := by exact s4_1
      have r255_2 : x > 0 := by exact s4_8_1
      have s4_8_25 : abs (Real.sqrt x - Real.sqrt c) < ε := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := abs (Real.sqrt x - Real.sqrt c)) (y := ε) (c := Real.sqrt c) s4_4)).mpr s4_8_24
      -- 4.8.26. substitute g(x) = √x (line 4.8.8) into line 4.8.25
      have r260_1 : c > 0 := by exact s4_1
      have s4_8_26 : abs (g x - Real.sqrt c) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - Real.sqrt c) < ε)) s4_8_8.symm s4_8_25
      -- 4.8.27. substitute g(c) = √c (line 4.8.9) into line 4.8.26
      exact Eq.subst (motive := (fun t : ℝ => abs (g x - t) < ε)) s4_8_9.symm s4_8_26
    -- 4.9. exhibit, from 4.6, 4.7, 4.8
    exact ⟨ε * Real.sqrt c, ⟨s4_7, s4_8⟩⟩
  -- 5. def:continuous-on f := g, from 1, 4
  have r270_1 : Set.MapsTo g D (Set.univ : Set ℝ) := by exact s3
  exact ((Parley.Items.Stdlib.Calculus.def_continuous_on (f := g) (D := D) s1)).mpr s4

end Parley.Tests.Elaborator.AMapOverASetBindingItsLetter.AMapOverASetBindingItsLetter
