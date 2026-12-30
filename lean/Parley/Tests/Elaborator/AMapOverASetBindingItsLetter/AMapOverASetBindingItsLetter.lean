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
public import Mathlib.Data.Set.Function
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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-map-over-a-set-binding-its-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapOverASetBindingItsLetter.AMapOverASetBindingItsLetter

theorem a_map_over_a_set_binding_its_letter (g : ℝ → ℝ) (hD2 : ∀ x : ℝ, x ∈ {x : ℝ | x > 0} → g x = Real.sqrt x) :
    ({x : ℝ | x > 0} ⊆ {x : ℝ | x > 0} ∧ (∀ c ∈ {x : ℝ | x > 0}, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ a ∈ {x : ℝ | x > 0}, abs (a - c) < δ → abs (g a - g c) < ε)))) := by
  set! D : Set ℝ := {x : ℝ | x > 0} with hD1
  change ∀ x : ℝ, x ∈ D → g x = Real.sqrt x at hD2
  change (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε))))
  -- 1. proof
  have s1 : ∀ x ∈ D, True := by
    intro x hK1
    -- 1.1. def:set-builder, from D1, K1
    have s1_1 : x > 0 := by
      have hI : 0 < x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℝ => 0 < x)) (X := (Set.univ : Set ℝ)) (u := x))).mp (by simpa only [hD1, Set.mem_ofPred_eq, gt_iff_lt, Set.sep_univ] using hK1)).2)
      exact hI
    -- 1.2. inequalities
    have s1_2 : x ≥ 0 := by linarith only [s1_1]
    -- 1.3. def:sqrt, from 1.1, 1.2
    have s1_3a : Real.sqrt x ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := x) s1_2)
    have s1_3b : Real.sqrt x ^ 2 = x := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := x) s1_2)
    -- 1.4. D2, from K1
    have r42_1 : x > 0 := by exact s1_1
    have s1_4 : g x = Real.sqrt x := by simp (disch := omega) only [hD2 _ hK1]
    -- 1.5. substitute g(x) = √x (line 1.4) into line 1.3
    exact trivial
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo g D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 3. proof
  have s3 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)) := by
    intro c hK2
    intro ε
    intro hA1
    -- 3.1. def:set-builder, from D1, K2
    have s3_1 : c > 0 := by
      have hI : 0 < c := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℝ => 0 < x)) (X := (Set.univ : Set ℝ)) (u := c))).mp (by simpa only [hD1, Set.mem_ofPred_eq, gt_iff_lt, Set.sep_univ] using hK2)).2)
      exact hI
    -- 3.2. inequalities
    have s3_2 : c ≥ 0 := by linarith only [s3_1]
    -- 3.3. def:sqrt x := c, from 3.1, 3.2
    have s3_3a : Real.sqrt c ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := c) s3_2)
    have s3_3b : Real.sqrt c ^ 2 = c := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := c) s3_2)
    -- 3.4. contradiction
    have r71_1 : c > 0 := by exact s3_1
    have s3_4 : Real.sqrt c > 0 := by
      by_contra hS1
      -- 3.4.1. inequalities, from S1
      have r76_1 : c > 0 := by exact s3_1
      have s3_4_1 : Real.sqrt c ≤ 0 := by linarith only [hS1]
      -- 3.4.2. inequalities, from 3.3
      have r81_1 : c > 0 := by exact s3_1
      have s3_4_2 : Real.sqrt c ≥ 0 := by linarith only [s3_3a]
      -- 3.4.3. antisymmetry, from 3.4.1, 3.4.2
      have r85_1 : c > 0 := by exact s3_1
      have s3_4_3 : Real.sqrt c = 0 := le_antisymm s3_4_1 s3_4_2
      -- 3.4.4. substitute √c = 0 (line 3.4.3)
      have r90_1 : c > 0 := by exact s3_1
      have s3_4_4 : Real.sqrt c ^ 2 = 0 ^ 2 := congrArg (fun t : ℝ => t ^ 2) s3_4_3
      -- 3.4.5. arithmetic
      have s3_4_5 : (0 ^ 2 : ℤ) = 0 := by norm_num
      -- 3.4.6. calculation
      have s3_4_6 : c = 0 := by
        calc c = Real.sqrt c ^ 2 := s3_3b.symm
          _ = 0 ^ 2 := s3_4_4
          _ = 0 := by (have hyp := s3_4_5; revert hyp; norm_num)
      -- 3.4.7. inequalities
      have s3_4_7 : c ≤ 0 := by linarith only [s3_4_6]
      -- 3.4.8. inequalities, from 3.4.7
      have s3_4_8 : ¬ c > 0 := by linarith only [s3_4_7]
      exact s3_4_8 s3_1
    -- 3.5. mun:less-scaled x := 0, y := √c, c := ε, from A1, 3.3, 3.4
    have r112_1 : c > 0 := by exact s3_1
    have s3_5 : ε * 0 < ε * Real.sqrt c := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (0 : ℝ)) (y := Real.sqrt c) (c := ε) hA1)).mp s3_4
    -- 3.6. membership, from 3.3
    have r116_1 : c > 0 := by exact s3_1
    -- 3.7. inequalities, from 3.3, 3.5
    have r120_1 : c > 0 := by exact s3_1
    have s3_7 : ε * Real.sqrt c > 0 := by linarith only [s3_5]
    -- 3.8. proof
    have r124_1 : c > 0 := by exact s3_1
    have s3_8 : ∀ x ∈ D, abs (x - c) < ε * Real.sqrt c → abs (g x - g c) < ε := by
      intro x hK4
      intro hA2
      -- 3.8.1. def:set-builder, from D1, K4
      have s3_8_1 : x > 0 := by
        have hI : 0 < x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℝ => 0 < x)) (X := (Set.univ : Set ℝ)) (u := x))).mp (by simpa only [hD1, Set.mem_ofPred_eq, gt_iff_lt, Set.sep_univ] using hK4)).2)
        exact hI
      -- 3.8.2. inequalities
      have s3_8_2 : x ≥ 0 := by linarith only [s3_8_1]
      -- 3.8.3. def:sqrt, from 3.8.1, 3.8.2
      have s3_8_3a : Real.sqrt x ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := x) s3_8_2)
      have s3_8_3b : Real.sqrt x ^ 2 = x := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := x) s3_8_2)
      -- 3.8.4. membership, from 3.1, 3.8.1
      -- 3.8.5. mun:abs-real x := x − c, from 3.8.4
      -- 3.8.6. membership, from 3.3, 3.8.3
      have r147_1 : c > 0 := by exact s3_1
      have r147_2 : x > 0 := by exact s3_8_1
      -- 3.8.7. mun:abs-real x := √x − √c, from 3.8.6
      have r152_1 : c > 0 := by exact s3_1
      have r152_2 : x > 0 := by exact s3_8_1
      -- 3.8.8. D2, from K4
      have r157_1 : x > 0 := by exact s3_8_1
      have s3_8_8 : g x = Real.sqrt x := by simp (disch := omega) only [hD2 _ hK4]
      -- 3.8.9. D2, from K2
      have r161_1 : c > 0 := by exact s3_1
      have s3_8_9 : g c = Real.sqrt c := by simp (disch := omega) only [hD2 _ hK2]
      -- 3.8.10. algebra, from 3.3, 3.8.3
      have r165_1 : c > 0 := by exact s3_1
      have r165_2 : x > 0 := by exact s3_8_1
      have s3_8_10 : (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) = x - c := by linear_combination (-1) * s3_3b + s3_8_3b
      -- 3.8.11. inequalities, from 3.3, 3.8.3
      have r170_1 : c > 0 := by exact s3_1
      have r170_2 : x > 0 := by exact s3_8_1
      have s3_8_11 : Real.sqrt x + Real.sqrt c ≥ 0 := by linarith only [s3_3a, s3_8_3a]
      -- 3.8.12. mun:abs-nonneg x := √x − √c, from 3.8.6
      have r175_1 : c > 0 := by exact s3_1
      have r175_2 : x > 0 := by exact s3_8_1
      have s3_8_12 : abs (Real.sqrt x - Real.sqrt c) ≥ 0 := by
        have hI : abs (Real.sqrt x - Real.sqrt c) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (Real.sqrt x : ℂ) - (Real.sqrt c : ℂ))))
        exact hI
      -- 3.8.13. def:abs x := √x + √c, from 3.8.11
      have r180_1 : c > 0 := by exact s3_1
      have r180_2 : x > 0 := by exact s3_8_1
      have s3_8_13 : abs (Real.sqrt x + Real.sqrt c) = Real.sqrt x + Real.sqrt c := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := Real.sqrt x + Real.sqrt c)) s3_8_11
      -- 3.8.14. substitute (√x − √c)·(√x + √c) = x − c (line 3.8.10)
      have r186_1 : c > 0 := by exact s3_1
      have r186_2 : x > 0 := by exact s3_8_1
      have s3_8_14 : abs (x - c) = abs ((Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c)) := congrArg (fun t : ℝ => abs t) s3_8_10.symm
      -- 3.8.15. mun:abs-product x := √x − √c, y := √x + √c, from 3.8.6
      have r191_1 : c > 0 := by exact s3_1
      have r191_2 : x > 0 := by exact s3_8_1
      have s3_8_15 : abs ((Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c)) = abs (Real.sqrt x - Real.sqrt c) * abs (Real.sqrt x + Real.sqrt c) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := Real.sqrt x - Real.sqrt c) (y := Real.sqrt x + Real.sqrt c))
      -- 3.8.16. substitute |√x + √c| = √x + √c (line 3.8.13)
      have r197_1 : c > 0 := by exact s3_1
      have r197_2 : x > 0 := by exact s3_8_1
      have s3_8_16 : abs (Real.sqrt x - Real.sqrt c) * abs (Real.sqrt x + Real.sqrt c) = abs (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) := congrArg (fun t : ℝ => abs (Real.sqrt x - Real.sqrt c) * t) s3_8_13
      -- 3.8.17. calculation
      have r202_1 : c > 0 := by exact s3_1
      have r202_2 : x > 0 := by exact s3_8_1
      have s3_8_17 : abs (x - c) = abs (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) := by
        calc abs (x - c) = abs ((Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c)) := s3_8_14
          _ = abs (Real.sqrt x - Real.sqrt c) * abs (Real.sqrt x + Real.sqrt c) := s3_8_15
          _ = abs (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) := s3_8_16
      -- 3.8.18. mun:product-nonneg x := |√x − √c|, y := √x, from 3.8.3, 3.8.7, 3.8.12
      have r210_1 : c > 0 := by exact s3_1
      have r210_2 : x > 0 := by exact s3_8_1
      have s3_8_18 : abs (Real.sqrt x - Real.sqrt c) * Real.sqrt x ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := abs (Real.sqrt x - Real.sqrt c)) (y := Real.sqrt x) s3_8_12 s3_8_3a)
      -- 3.8.19. algebra, from 3.3, 3.8.3
      have r215_1 : c > 0 := by exact s3_1
      have r215_2 : x > 0 := by exact s3_8_1
      have s3_8_19 : abs (Real.sqrt x - Real.sqrt c) * (Real.sqrt x + Real.sqrt c) = abs (Real.sqrt x - Real.sqrt c) * Real.sqrt x + Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) := by ring1
      -- 3.8.20. transitivity, from 3.8.17, 3.8.19
      have r220_1 : c > 0 := by exact s3_1
      have r220_2 : x > 0 := by exact s3_8_1
      have s3_8_20 : abs (x - c) = abs (Real.sqrt x - Real.sqrt c) * Real.sqrt x + Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) := by exact Eq.trans s3_8_17 s3_8_19
      -- 3.8.21. inequalities
      have r225_1 : c > 0 := by exact s3_1
      have r225_2 : x > 0 := by exact s3_8_1
      have s3_8_21 : Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) ≤ abs (Real.sqrt x - Real.sqrt c) * Real.sqrt x + Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) := by linarith only [s3_8_18]
      -- 3.8.22. transitivity, from 3.8.21, 3.8.20
      have r235_1 : c > 0 := by exact s3_1
      have r235_2 : x > 0 := by exact s3_8_1
      have s3_8_22 : Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) ≤ abs (x - c) := by exact LE.le.trans_eq s3_8_21 s3_8_20.symm
      -- 3.8.23. algebra, from 3.3
      have r242_1 : c > 0 := by exact s3_1
      have s3_8_23 : ε * Real.sqrt c = Real.sqrt c * ε := by ring1
      -- 3.8.24. transitivity, from 3.8.22, A2, 3.8.23
      have r246_1 : c > 0 := by exact s3_1
      have r246_2 : x > 0 := by exact s3_8_1
      have s3_8_24 : Real.sqrt c * abs (Real.sqrt x - Real.sqrt c) < Real.sqrt c * ε := by exact LT.lt.trans_eq (lt_of_le_of_lt s3_8_22 hA2) s3_8_23
      -- 3.8.25. mun:less-scaled x := |√x − √c|, y := ε, c := √c, from 3.3, 3.4, 3.8.7, 3.8.24
      have r254_1 : c > 0 := by exact s3_1
      have r254_2 : x > 0 := by exact s3_8_1
      have s3_8_25 : abs (Real.sqrt x - Real.sqrt c) < ε := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := abs (Real.sqrt x - Real.sqrt c)) (y := ε) (c := Real.sqrt c) s3_4)).mpr s3_8_24
      -- 3.8.26. substitute g(x) = √x (line 3.8.8) into line 3.8.25
      have r259_1 : c > 0 := by exact s3_1
      have s3_8_26 : abs (g x - Real.sqrt c) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - Real.sqrt c) < ε)) s3_8_8.symm s3_8_25
      -- 3.8.27. substitute g(c) = √c (line 3.8.9) into line 3.8.26
      exact Eq.subst (motive := (fun t : ℝ => abs (g x - t) < ε)) s3_8_9.symm s3_8_26
    -- 3.9. exhibit, from 3.6, 3.7, 3.8
    exact ⟨ε * Real.sqrt c, ⟨s3_7, s3_8⟩⟩
  -- 4. mun:subset-self
  have s4 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 5. substitute
  have s5 : D ⊆ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : D ⊆ D := by exact s4
    exact row1
  -- 6. def:continuous-on f := g, from 3, 5
  exact ⟨s5, s3⟩

end Parley.Tests.Elaborator.AMapOverASetBindingItsLetter.AMapOverASetBindingItsLetter
