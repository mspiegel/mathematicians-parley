module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Wiedijk.CircleArea.RootDefined
public import Parley.Proofs.Wiedijk.CircleArea.UnderTheRoot
public import Parley.Stdlib.Continuity.ContinuousComposite
public import Parley.Stdlib.Continuity.ContinuousNumberMinus
public import Parley.Stdlib.Continuity.ContinuousPower
public import Parley.Stdlib.Continuity.ContinuousSqrt
public import Parley.Stdlib.Derivatives.ContinuousScaledByRule

/-! Written from proofs/wiedijk/circle-area.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CircleArea.ChordContinuous

lemma chord_continuous (r : ℝ) (f : ℝ → ℝ) (hH2 : Set.MapsTo f (Set.Icc (-r) r : Set ℝ) (Set.univ : Set ℝ)) (hH3 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), f t = 2 * Real.sqrt (r ^ 2 - t ^ 2)) :
    ((Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ) ∧ (∀ c ∈ (Set.Icc (-r) r : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (-r) r : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) := by
  have r105_1 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), r ^ 2 - t ^ 2 ≥ 0 := by intro t h_t; (exact (Parley.Proofs.Wiedijk.CircleArea.RootDefined.root_defined (r := r) (t := t) h_t))
  set! s : ℝ → ℝ := fun t : ℝ => t ^ 2 with hD1
  set! p : ℝ → ℝ := fun t : ℝ => r ^ 2 - t ^ 2 with hD2
  have r115_1 : ∀ y ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ), y ≥ 0 := by intro y h_y; (exact (((Parley.Items.Stdlib.Calculus.def_interval (x := y) (a := (0 : ℝ)) (b := r ^ 2))).mp h_y).1.2)
  set! q : ℝ → ℝ := fun y : ℝ => Real.sqrt y with hD3
  set! w : ℝ → ℝ := fun t : ℝ => q (p t) with hD4
  -- 1. mun:interval-real a := −r, b := r
  have s1 : (Set.Icc (-r) r : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := -r) (b := r))
  -- 2. mun:interval-real a := 0, b := r²
  have s2 : (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := r ^ 2))
  -- 3. thm:continuous-power D := [−r, r], n := 2, from D1, 1
  have s3 : (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ) ∧ (∀ c ∈ (Set.Icc (-r) r : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (-r) r : Set ℝ), abs (x - c) < δ → abs (s x - s c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousPower.continuous_power (D := (Set.Icc (-r) r : Set ℝ)) s1 (n := (2 : ℤ)) (by norm_num))
  -- 4. proof
  have s4 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), p t = r ^ 2 - s t := by
    intro t hK1
    -- 4.1. calculation
    have r135_1 : t ∈ (Set.Icc (-r) r : Set ℝ) := by exact hK1
    calc p t = r ^ 2 - t ^ 2 := by simp (disch := omega) only [hD2]
      _ = r ^ 2 - s t := by simp (disch := omega) only [hD1]
  -- 5. membership, from D1
  have s5 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), True := by intro t h_t; exact by trivial
  -- 6. mun:function-into, from 5
  have s6 : Set.MapsTo s (Set.Icc (-r) r : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := s) (X := (Set.Icc (-r) r : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 7. membership, from D2
  have s7 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), True := by intro t h_t; exact by trivial
  -- 8. mun:function-into, from 7
  have s8 : Set.MapsTo p (Set.Icc (-r) r : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := p) (X := (Set.Icc (-r) r : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 9. thm:continuous-number-minus D := [−r, r], f := s, g := p, k := r², from 1, 3, 4, 6, 8
  have s9 : (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ) ∧ (∀ c ∈ (Set.Icc (-r) r : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (-r) r : Set ℝ), abs (x - c) < δ → abs (p x - p c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousNumberMinus.continuous_number_minus (D := (Set.Icc (-r) r : Set ℝ)) s1 (f := s) (Set.mapsTo_univ _ _) (g := p) (Set.mapsTo_univ _ _) (k := r ^ 2) s3 s4)
  -- 10. proof
  have s10 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), p t ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) := by
    intro t hK2
    -- 10.1. lem:under-the-root, from K2
    have s10_1 : r ^ 2 - t ^ 2 ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) := by exact (Parley.Proofs.Wiedijk.CircleArea.UnderTheRoot.under_the_root (r := r) (t := t) hK2)
    -- 10.2. D2, from K2
    have s10_2 : p t = r ^ 2 - t ^ 2 := by simp (disch := omega) only [hD2]
    -- 10.3. substitute p(t) = r² − t² (line 10.2) into line 10.1
    exact Eq.subst (motive := (fun u : ℝ => u ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ))) s10_2.symm s10_1
  -- 11. mun:function-into, from 10
  have s11 : Set.MapsTo p (Set.Icc (-r) r : Set ℝ) (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := p) (X := (Set.Icc (-r) r : Set ℝ)) (Y := (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ)) s10)
  -- 12. proof
  have s12 : ∀ y ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ), y ≥ 0 := by
    intro y hK3
    -- 12.1. def:interval a := 0, b := r², x := y, from K3
    exact (((Parley.Items.Stdlib.Calculus.def_interval (x := y) (a := (0 : ℝ)) (b := r ^ 2))).mp hK3).1.2
  -- 13. D3
  have r182_1 : ∀ y ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ), y ≥ 0 := by exact s12
  have s13 : ∀ y ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ), q y = Real.sqrt y := by simp (disch := omega) only [hD3, implies_true]
  -- 14. proof
  have s14 : ∀ y ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ), True := by
    intro y hK4
    -- 14.1. instantiate y := y in line 12, from K4
    have s14_1 : y ≥ 0 := by exact (s12 y hK4)
    -- 14.2. def:sqrt x := y, from 14.1
    -- 14.3. membership, from D3, K4, 14.2
    exact trivial
  -- 15. mun:function-into, from 14
  have s15 : Set.MapsTo q (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := q) (X := (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 16. thm:continuous-sqrt D := [0, r²], h := q, from 2, 12, 13, 15
  have s16 : (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) ⊆ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) ∧ (∀ c ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ), abs (x - c) < δ → abs (q x - q c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousSqrt.continuous_sqrt (D := (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ)) s2 s12 (h := q) (Set.mapsTo_univ _ _) s13)
  -- 17. D4
  have s17 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), w t = q (p t) := by simp (disch := omega) only [hD4, implies_true]
  -- 18. proof
  have s18 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), True := by
    intro t hK5
    -- 18.1. membership, from D4, K5, 15
    have r213_1 : p t ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) := s11 hK5
    exact trivial
  -- 19. mun:function-into, from 18
  have s19 : Set.MapsTo w (Set.Icc (-r) r : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := w) (X := (Set.Icc (-r) r : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 20. thm:continuous-composite D := [−r, r], E := [0, r²], g := p, f := q, h := w, from 1, 2, 9, 11, 15, 16, 17, 19
  have s20 : (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ) ∧ (∀ c ∈ (Set.Icc (-r) r : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (-r) r : Set ℝ), abs (x - c) < δ → abs (w x - w c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousComposite.continuous_composite (D := (Set.Icc (-r) r : Set ℝ)) s1 (E := (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ)) s2 (g := p) s11 (f := q) (Set.mapsTo_univ _ _) (h := w) (Set.mapsTo_univ _ _) s17 s9 s16)
  -- 21. proof
  have s21 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), f t = 2 * w t := by
    intro t hK6
    -- 21.1. lem:root-defined, from K6
    have s21_1 : r ^ 2 - t ^ 2 ≥ 0 := by exact (Parley.Proofs.Wiedijk.CircleArea.RootDefined.root_defined (r := r) (t := t) hK6)
    -- 21.2. calculation
    have r231_1 : t ∈ (Set.Icc (-r) r : Set ℝ) := by exact hK6
    have r231_2 : r ^ 2 - t ^ 2 ∈ (Set.Icc (0 : ℝ) (r ^ 2) : Set ℝ) := by exact (Parley.Proofs.Wiedijk.CircleArea.UnderTheRoot.under_the_root (r := r) (t := t) hK6)
    have r231_3 : r ^ 2 - t ^ 2 ≥ 0 := by exact s21_1
    have s21_2 : w t = Real.sqrt (r ^ 2 - t ^ 2) := by
      calc w t = q (p t) := by simp (disch := omega) only [hD4]
        _ = q (r ^ 2 - t ^ 2) := by simp (disch := omega) only [hD2]
        _ = Real.sqrt (r ^ 2 - t ^ 2) := by simp (disch := omega) only [hD3]
    -- 21.3. calculation
    have r240_1 : r ^ 2 - t ^ 2 ≥ 0 := by exact s21_1
    calc f t = 2 * Real.sqrt (r ^ 2 - t ^ 2) := by exact (hH3 t hK6)
      _ = 2 * w t := congrArg (fun u : ℝ => 2 * u) s21_2.symm
  -- 22. thm:continuous-scaled-by-rule D := [−r, r], f := w, h := f, k := 2, from 1, 19, 20, 21
  exact (Parley.Stdlib.Derivatives.ContinuousScaledByRule.continuous_scaled_by_rule (D := (Set.Icc (-r) r : Set ℝ)) s1 (f := w) (Set.mapsTo_univ _ _) (h := f) (Set.mapsTo_univ _ _) (k := (2 : ℝ)) s21 s20)

end Parley.Proofs.Wiedijk.CircleArea.ChordContinuous
