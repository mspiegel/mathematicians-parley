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
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativePlusLinear

theorem derivative_plus_linear (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (c : ℝ) (hH4 : c ∈ D) (K : ℝ) (m : ℝ) (hH7 : ∀ x ∈ D, g x = f x + m * x) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - K) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - (K + m)) < ε))) := by
  -- 1. mun:in-subset, from H1, H4
  -- 2. mun:function-domain, from H2
  have s2 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 3. mun:function-domain, from H3
  have s3 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 4. D1, from H8
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - K) < ε)) := hH8
  -- 5. instantiate x := c in H7, from H4
  have s5 : g c = f c + m * c := by exact (hH7 c hH4)
  -- 6. proof
  have s6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - (K + m)) < ε)) := by
    intro ε
    intro hK2
    -- 6.1. instantiate ε := ε in line 4, from K2
    have s6_1 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - K) < ε) := by exact (s4 ε hK2)
    -- 6.2. obtain p from line 6.1
    obtain ⟨p, ⟨⟨s6_2a, s6_2b⟩, s6_2c⟩⟩ := s6_1
    -- 6.3. substitute
    have s6_3 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := by
      have c1 : D = D := congrArg (fun t : Set ℝ => t) s2
      have row1 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t)) c1 s6_2b
      have c2 : D = D := congrArg (fun t : Set ℝ => t) s3.symm
      have row2 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t)) c2 row1
      exact row2
    -- 6.4. proof
    have s6_4 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs ((g x - g c) / (x - c) - (K + m)) < ε := by
      intro x
      intro hK4
      -- 6.4.1. instantiate x := x in line 6.2, from K4
      have s6_4_1 : abs ((f x - f c) / (x - c) - K) < ε := by exact (s6_2c x hK4)
      -- 6.4.2. mun:abs-difference-lt δ := p, from K4, 1
      have s6_4_2 : c - p < x ∧ x < c + p := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := p))).mp hK4.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := p))).mp hK4.2).2⟩
      -- 6.4.3. def:open-interval a := c − p, b := c + p, from 6.4.2
      have s6_4_3 : x ∈ (Set.Ioo (c - p) (c + p) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := c - p) (b := c + p))).mpr ⟨⟨by trivial, s6_4_2.1⟩, s6_4_2.2⟩
      -- 6.4.4. mun:in-subset, from 6.2, 6.4.3
      have s6_4_4 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - p) (c + p) : Set ℝ)) (Y := D) (u := x) s6_2b s6_4_3)
      -- 6.4.5. substitute
      have s6_4_5 : x ∈ D := by
        have c1 : D = D := congrArg (fun t : Set ℝ => t) s2
        have row1 : x ∈ D := Eq.subst (motive := (fun t : Set ℝ => x ∈ t)) c1 s6_4_4
        exact row1
      -- 6.4.6. instantiate x := x in H7, from 6.4.5
      have s6_4_6 : g x = f x + m * x := by exact (hH7 x s6_4_5)
      -- 6.4.7. mun:abs-positive x := x − c, from K4, 1
      have s6_4_7 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hK4.1))
        exact hI
      -- 6.4.8. calculation
      have r3793_4 : x - c ≠ 0 := by exact s6_4_7
      have s6_4_8 : (g x - g c) / (x - c) - (K + m) = (f x - f c) / (x - c) - K := by
        calc (g x - g c) / (x - c) - (K + m) = (f x + m * x - g c) / (x - c) - (K + m) := congrArg (fun t : ℝ => (t - g c) / (x - c) - (K + m)) s6_4_6
          _ = (f x + m * x - (f c + m * c)) / (x - c) - (K + m) := congrArg (fun t : ℝ => (f x + m * x - t) / (x - c) - (K + m)) s5
          _ = (f x - f c) / (x - c) - K := by have hz1 : x - c ≠ 0 := r3793_4; field
      -- 6.4.9. calculation
      have r3803_1 : x - c ≠ 0 := by exact s6_4_7
      calc abs ((g x - g c) / (x - c) - (K + m)) = abs ((f x - f c) / (x - c) - K) := congrArg (fun t : ℝ => abs t) s6_4_8
        _ < ε := s6_4_1
    -- 6.5. exhibit, from 6.2, 6.3, 6.4
    exact ⟨p, ⟨⟨s6_2a, s6_3⟩, s6_4⟩⟩
  -- 7. D1 f := g, L := K + m, from 6
  exact s6

end Parley.Stdlib.Derivatives.DerivativePlusLinear
