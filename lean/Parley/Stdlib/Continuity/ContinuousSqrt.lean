module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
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

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousSqrt

theorem continuous_sqrt (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (hH2 : ∀ x ∈ D, x ≥ 0) (h : ℝ → ℝ) (hH3 : Set.MapsTo h D (Set.univ : Set ℝ)) (hH4 : ∀ x ∈ D, h x = Real.sqrt x) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (h x - h c) < ε)))) := by
  -- 1. mun:subset-self
  have s1 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 2. substitute
  have s2 : D ⊆ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : D ⊆ D := by exact s1
    exact row1
  -- 3. proof
  have s3 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (h x - h c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 3.1. mun:in-subset, from H1, K1
    -- 3.2. instantiate x := c in H2, from K1
    have s3_2 : c ≥ 0 := by exact (hH2 c hK1)
    set! v : ℝ := Real.sqrt c with hD3
    -- 3.3. def:sqrt x := c, from D3, 3.1, 3.2
    have s3_3a : v ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := c) s3_2)
    have s3_3b : v ^ 2 = c := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := c) s3_2)
    -- 3.4. calculation
    have r3073_1 : c ≥ 0 := by exact s3_2
    have s3_4 : h c = v := by
      calc h c = Real.sqrt c := by exact (hH4 c hK1)
        _ = v := by simp (disch := omega) only [hD3]
    -- 3.5. inequalities
    have s3_5 : ε ≥ 0 := by linarith only [hK3]
    -- 3.6. mun:square-positive x := ε
    have r3084_1 : ε ≠ 0 := ne_of_gt (by linarith only [hK3])
    have s3_6 : ε ^ 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_positive (x := ε) r3084_1)
    -- 3.7. proof
    have s3_7 : ∀ x ∈ D, abs (x - c) < ε ^ 2 → abs (h x - h c) < ε := by
      intro x hK4
      intro hK5
      -- 3.7.1. mun:in-subset, from H1, K4
      -- 3.7.2. instantiate x := x in H2, from K4
      have s3_7_2 : x ≥ 0 := by exact (hH2 x hK4)
      set! u : ℝ := Real.sqrt x with hD4
      -- 3.7.3. def:sqrt, from D4, 3.7.1, 3.7.2
      have s3_7_3a : u ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := x) s3_7_2)
      have s3_7_3b : u ^ 2 = x := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := x) s3_7_2)
      -- 3.7.4. calculation
      have r3106_1 : x ≥ 0 := by exact s3_7_2
      have s3_7_4 : h x = u := by
        calc h x = Real.sqrt x := by exact (hH4 x hK4)
          _ = u := by simp (disch := omega) only [hD4]
      -- 3.7.5. inequalities
      have s3_7_5 : v - (u + v) ≤ u := by linarith only [s3_7_3a]
      -- 3.7.6. inequalities
      have s3_7_6 : u ≤ v + (u + v) := by linarith only [s3_3a]
      -- 3.7.7. mun:abs-difference-le x := u, c := v, δ := u + v, from 3.7.5, 3.7.6
      have s3_7_7 : abs (u - v) ≤ u + v := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_le (x := u) (c := v) (δ := u + v))).mpr ⟨s3_7_5, s3_7_6⟩
      -- 3.7.8. mun:abs-nonneg x := u − v
      have s3_7_8 : abs (u - v) ≥ 0 := by
        have hI : abs (u - v) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (u : ℂ) - (v : ℂ))))
        exact hI
      -- 3.7.9. inequalities, from 3.3, 3.7.3
      have s3_7_9 : u + v ≥ 0 := by linarith only [s3_3a, s3_7_3a]
      -- 3.7.10. def:abs x := u + v, from 3.7.9
      have s3_7_10 : abs (u + v) = u + v := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := u + v)) s3_7_9
      -- 3.7.11. calculation
      have s3_7_11 : (u + v) * (u - v) = x - c := by
        calc (u + v) * (u - v) = u ^ 2 - v ^ 2 := by ring1
          _ = x - v ^ 2 := congrArg (fun t : ℝ => t - v ^ 2) s3_7_3b
          _ = x - c := congrArg (fun t : ℝ => x - t) s3_3b
      -- 3.7.12. calculation
      have s3_7_12 : abs (u - v) ^ 2 < ε ^ 2 := by
        calc abs (u - v) ^ 2 = abs (u - v) * abs (u - v) := by ring1
          _ ≤ (u + v) * abs (u - v) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := abs (u - v)) (y := u + v) (c := abs (u - v)) s3_7_7 s3_7_8)
          _ = abs (u + v) * abs (u - v) := congrArg (fun t : ℝ => t * abs (u - v)) s3_7_10.symm
          _ = abs ((u + v) * (u - v)) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := u + v) (y := u - v)).symm
          _ = abs (x - c) := congrArg (fun t : ℝ => abs t) s3_7_11
          _ < ε ^ 2 := hK5
      -- 3.7.13. mun:square-less x := |u − v|, y := ε, from 3.5, 3.7.8, 3.7.12
      have s3_7_13 : abs (u - v) < ε := ((Parley.Items.Stdlib.Numbers.mun_square_less (x := abs (u - v)) (y := ε) s3_7_8 s3_5)).mpr s3_7_12
      -- 3.7.14. substitute
      have c1 : u = h x := congrArg (fun t : ℝ => t) s3_7_4.symm
      have row1 : abs (h x - v) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - v) < ε)) c1 s3_7_13
      have c2 : v = h c := congrArg (fun t : ℝ => t) s3_4.symm
      have row2 : abs (h x - h c) < ε := Eq.subst (motive := (fun t : ℝ => abs (h x - t) < ε)) c2 row1
      exact row2
    -- 3.8. exhibit, from 3.6, 3.7
    exact ⟨ε ^ 2, ⟨s3_6, s3_7⟩⟩
  -- 4. D2 f := h, from 2, 3
  exact ⟨s2, s3⟩

end Parley.Stdlib.Continuity.ContinuousSqrt
