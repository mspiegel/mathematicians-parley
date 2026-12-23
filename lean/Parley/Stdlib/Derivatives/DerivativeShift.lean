module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeShift

theorem derivative_shift (g : ℝ → ℝ) (h : ℝ → ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (hH6 : ∀ x : ℝ, h x = g (x - b)) (hH7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - b - δ) (c - b + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - (c - b)) ∧ abs (x - (c - b)) < δ → abs ((g x - g (c - b)) / (x - (c - b)) - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)) := by
    intro ε
    intro hA1
    -- 1. D1 f := g, c := c − b, from H7
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - b - δ) (c - b + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - (c - b)) ∧ abs (x - (c - b)) < δ → abs ((g x - g (c - b)) / (x - (c - b)) - L) < ε)) := hH7
    -- 2. instantiate ε := ε in line 1, from A1
    have s2 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - b - δ) (c - b + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - (c - b)) ∧ abs (x - (c - b)) < δ → abs ((g x - g (c - b)) / (x - (c - b)) - L) < ε) := by exact (s1 ε hA1)
    -- 3. obtain p from line 2
    obtain ⟨p, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2
    -- 4. restate 3
    have s4 : ∀ x : ℝ, 0 < abs (x - (c - b)) ∧ abs (x - (c - b)) < p → abs ((g x - g (c - b)) / (x - (c - b)) - L) < ε := by exact s3c
    -- 5. mun:open-interval-real a := c − p, b := c + p
    have s5 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := c - p) (b := c + p))
    -- 6. substitute
    have s6 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by
      have c1 : (Set.univ : Set ℝ) = (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.univ : Set ℝ)) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact s5
      exact row1
    -- 7. instantiate x := c in H6
    have s7 : h c = g (c - b) := by exact (hH6 c)
    -- 8. proof
    have s8 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs ((h x - h c) / (x - c) - L) < ε := by
      intro x
      intro hA2
      -- 8.1. algebra
      have s8_1 : x - b - (c - b) = x - c := by ring1
      -- 8.2. substitute (x − b) − (c − b) = x − c (line 8.1) into A2
      have s8_2 : 0 < abs (x - b - (c - b)) ∧ abs (x - b - (c - b)) < p := Eq.subst (motive := (fun t : ℝ => 0 < abs t ∧ abs t < p)) s8_1.symm hA2
      -- 8.3. instantiate x := x − b in line 4, from 8.2
      have s8_3 : abs ((g (x - b) - g (c - b)) / (x - b - (c - b)) - L) < ε := by exact (s4 (x - b) s8_2)
      -- 8.4. mun:abs-positive x := x − c, from A2
      have s8_4 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 8.5. substitute (x − b) − (c − b) = x − c (line 8.1) into line 8.3
      have r4956_1 : x - c ≠ 0 := by exact s8_4
      have s8_5 : abs ((g (x - b) - g (c - b)) / (x - c) - L) < ε := Eq.subst (motive := (fun t : ℝ => abs ((g (x - b) - g (c - b)) / t - L) < ε)) s8_1 s8_3
      -- 8.6. instantiate x := x in H6
      have s8_6 : h x = g (x - b) := by exact (hH6 x)
      -- 8.7. substitute h(x) = g(x − b) (line 8.6) into line 8.5
      have r4963_1 : x - c ≠ 0 := by exact s8_4
      have s8_7 : abs ((h x - g (c - b)) / (x - c) - L) < ε := Eq.subst (motive := (fun t : ℝ => abs ((t - g (c - b)) / (x - c) - L) < ε)) s8_6.symm s8_5
      -- 8.8. substitute h(c) = g(c − b) (line 7) into line 8.7
      have r4967_1 : x - c ≠ 0 := by exact s8_4
      exact Eq.subst (motive := (fun t : ℝ => abs ((h x - t) / (x - c) - L) < ε)) s7.symm s8_7
    -- 9. exhibit, from 3, 6, 8
    exact ⟨p, ⟨⟨s3a, s6⟩, s8⟩⟩
  -- the suffices line. D1 f := h, from G
  exact hG

end Parley.Stdlib.Derivatives.DerivativeShift
