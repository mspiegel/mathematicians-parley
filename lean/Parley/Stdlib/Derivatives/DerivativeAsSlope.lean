module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeAsSlope

theorem derivative_as_slope (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (d : ℝ) (hH3 : d ∈ D) (M : ℝ) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - M) < ε))) (η : ℝ) (hH7 : η > 0) :
    (∃ δ : ℝ, δ > 0 ∧ (∀ y ∈ D, abs (y - d) < δ → (∃ u : ℝ, abs (u - M) < η ∧ f y - f d = u * (y - d)))) := by
  -- 1. mun:in-subset, from H1, H3
  -- 2. D1 c := d, L := M, from H5
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - M) < ε)) := hH5
  -- 3. instantiate ε := η in line 2, from H7
  have s3 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - M) < η) := by exact (s2 η hH7)
  -- 4. obtain p from line 3
  obtain ⟨p, ⟨⟨s4a, s4b⟩, s4c⟩⟩ := s3
  -- 5. restate 4
  have s5 : ∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < p → abs ((f x - f d) / (x - d) - M) < η := by exact s4c
  -- 6. membership, from H2, H3
  -- 7. proof
  have s7 : ∀ y ∈ D, abs (y - d) < p → (∃ u : ℝ, abs (u - M) < η ∧ f y - f d = u * (y - d)) := by
    intro y hK1
    intro hK2
    -- 7.1. mun:in-subset, from H1, K1
    -- 7.2. membership, from H2, K1
    -- 7.3. axi:excluded-middle P := y = d
    have s7_3 : y = d ∨ y ≠ d := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := y = d))
    -- 7.4. cases, from 7.3
    rcases s7_3 with hC1 | hC2
    · skip
      -- 7.4.1. algebra
      have s7_4_1 : M - M = 0 := by ring1
      -- 7.4.2. calculation
      have s7_4_2 : abs (M - M) < η := by
        calc abs (M - M) = abs 0 := congrArg (fun t : ℝ => abs t) s7_4_1
          _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
          _ < η := hH7
      -- 7.4.3. calculation
      have s7_4_3 : f y - f d = M * (y - d) := by
        calc f y - f d = f d - f d := congrArg (fun t : ℝ => f t - f d) hC1
          _ = M * (d - d) := by ring1
          _ = M * (y - d) := congrArg (fun t : ℝ => M * (t - d)) hC1.symm
      -- 7.4.4. exhibit, from 7.4.2, 7.4.3
      exact ⟨M, ⟨s7_4_2, s7_4_3⟩⟩
    · skip
      -- 7.4.5. algebra, from C2, 1, 7.1
      have s7_4_5 : y - d ≠ 0 := by intro hyp; exact hC2 (by linear_combination hyp)
      set! s : ℝ := (f y - f d) / (y - d) with hD6
      -- 7.4.6. mun:abs-positive x := y − d, from 1, 7.1, 7.4.5
      have s7_4_6 : 0 < abs (y - d) := by
        have hI : abs (y - d) > 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (y : ℂ) - (d : ℂ)))).mp (by exact_mod_cast s7_4_5))
        exact hI
      -- 7.4.7. instantiate x := y in line 5, from K2, 7.1, 7.4.6
      have s7_4_7 : abs ((f y - f d) / (y - d) - M) < η := by exact (s5 y ⟨s7_4_6, hK2⟩)
      -- 7.4.8. substitute s = (f(y) − f(d))/(y − d) (D6) into line 7.4.7
      have s7_4_8 : abs (s - M) < η := Eq.subst (motive := (fun t : ℝ => abs (t - M) < η)) hD6.symm s7_4_7
      -- 7.4.9. algebra, from D6, 7.4.5
      have s7_4_9 : f y - f d = s * (y - d) := by
        simp only [hD6] at ⊢
        have hz1 : y - d ≠ 0 := s7_4_5; field
      -- 7.4.10. exhibit, from 7.4.8, 7.4.9
      exact ⟨s, ⟨s7_4_8, s7_4_9⟩⟩
  -- 8. exhibit, from 4, 7
  exact ⟨p, ⟨s4a, s7⟩⟩

end Parley.Stdlib.Derivatives.DerivativeAsSlope
