module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ProductClose

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousScaled

theorem continuous_scaled (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (k : ℝ) (hH4 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (((fun _ : ℝ => (k : ℝ)) * f) x - ((fun _ : ℝ => (k : ℝ)) * f) c) < ε)))) := by
  -- 1. mun:function-domain, from H2
  have s1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 2. mun:subset-self
  have s2 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 3. calculation
  have s3 : D = D := by
    calc D = D := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_domain (X := D) (f := f) (c := k))
      _ = D := congrArg (fun t : Set ℝ => t) s1
  -- 4. substitute
  have s4 : D ⊆ D := by
    have c1 : D = D := congrArg (fun t : Set ℝ => t) s3.symm
    have row1 : D ⊆ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s2
    exact row1
  -- 5. D2, from H4
  have s5 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)) := hH4.2
  -- 6. algebra
  have s6 : k - k = 0 := by ring1
  -- 7. calculation
  have s7 : abs (k - k) = 0 := by
    calc abs (k - k) = abs 0 := congrArg (fun t : ℝ => abs t) s6
      _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
  -- 8. proof
  have s8 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (((fun _ : ℝ => (k : ℝ)) * f) x - ((fun _ : ℝ => (k : ℝ)) * f) c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 8.1. thm:product-close a := k, b := f(c), from K3
    have s8_1 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - k) < η ∧ abs (v - f c) < η → abs (u * v - k * f c) < ε) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := k) (b := f c) (ε := ε) hK3)
    -- 8.2. obtain r from line 8.1
    obtain ⟨r, ⟨s8_2a, s8_2b⟩⟩ := s8_1
    -- 8.3. restate 8.2
    have s8_3 : ∀ u : ℝ, ∀ v : ℝ, abs (u - k) < r ∧ abs (v - f c) < r → abs (u * v - k * f c) < ε := by exact s8_2b
    -- 8.4. transitivity, from 7, 8.2
    have s8_4 : abs (k - k) < r := by exact Eq.trans_lt s7 s8_2a
    -- 8.5. instantiate ε := r in line 5, from 8.2
    have s8_5 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < r) := by exact ((s5 c hK1) r s8_2a)
    -- 8.6. obtain p from line 8.5
    obtain ⟨p, ⟨s8_6a, s8_6b⟩⟩ := s8_5
    -- 8.7. proof
    have s8_7 : ∀ x ∈ D, abs (x - c) < p → abs (((fun _ : ℝ => (k : ℝ)) * f) x - ((fun _ : ℝ => (k : ℝ)) * f) c) < ε := by
      intro x hK4
      intro hK5
      -- 8.7.1. instantiate x := x in line 8.6, from K4, K5
      have s8_7_1 : abs (f x - f c) < r := by exact (s8_6b x hK4 hK5)
      -- 8.7.2. instantiate u := k, v := f(x) in line 8.3, from 8.4, 8.7.1
      have s8_7_2 : abs (k * f x - k * f c) < ε := by exact (s8_3 k (f x) ⟨s8_4, s8_7_1⟩)
      -- 8.7.3. mun:number-times-function-value c := k, from K4
      have s8_7_3 : ((fun _ : ℝ => (k : ℝ)) * f) x = k * f x := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_value (f := f) (X := D) (x := x) (c := k) hK4)
      -- 8.7.4. mun:number-times-function-value c := k, x := c, from K1
      have s8_7_4 : ((fun _ : ℝ => (k : ℝ)) * f) c = k * f c := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_value (f := f) (X := D) (x := c) (c := k) hK1)
      -- 8.7.5. substitute
      have c1 : k * f x = ((fun _ : ℝ => (k : ℝ)) * f) x := congrArg (fun t : ℝ => t) s8_7_3.symm
      have row1 : abs (((fun _ : ℝ => (k : ℝ)) * f) x - k * f c) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - k * f c) < ε)) c1 s8_7_2
      have c2 : k * f c = ((fun _ : ℝ => (k : ℝ)) * f) c := congrArg (fun t : ℝ => t) s8_7_4.symm
      have row2 : abs (((fun _ : ℝ => (k : ℝ)) * f) x - ((fun _ : ℝ => (k : ℝ)) * f) c) < ε := Eq.subst (motive := (fun t : ℝ => abs (((fun _ : ℝ => (k : ℝ)) * f) x - t) < ε)) c2 row1
      exact row2
    -- 8.8. exhibit, from 8.6, 8.7
    exact ⟨p, ⟨s8_6a, s8_7⟩⟩
  -- 9. D2 f := k·f, from 4, 8
  exact ⟨s4, s8⟩

end Parley.Stdlib.Continuity.ContinuousScaled
