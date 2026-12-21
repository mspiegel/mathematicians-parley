module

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

namespace Parley.Stdlib.Continuity.ContinuousLinear

theorem continuous_linear (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (m : ℝ) (b : ℝ) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ a ∈ D, abs (a - c) < δ → abs ((fun x : ℝ => m * x + b) a - (fun x : ℝ => m * x + b) c) < ε)))) := by
  -- 1. mun:in-subset, from H1
  have s1 : ∀ x ∈ D, True := by intro x h_x; (trivial)
  -- 2. proof
  have s2 : ∀ x ∈ D, True := by
    intro x hK1
    -- 2.1. membership, from 1
    exact trivial
  -- 3. mun:function-into, from 2
  have s3 : Set.MapsTo (fun x : ℝ => m * x + b) D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := (fun x : ℝ => m * x + b)) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 4. mun:function-domain Y := ℝ, from 3
  have s4 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := (fun x : ℝ => m * x + b)) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 5. mun:subset-self
  have s5 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 6. substitute
  have s6 : D ⊆ D := by
    have c1 : D = D := congrArg (fun t : Set ℝ => t) s4.symm
    have row1 : D ⊆ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s5
    exact row1
  -- 7. algebra
  have s7 : m - m = 0 := by ring1
  -- 8. calculation
  have s8 : abs (m - m) = 0 := by
    calc abs (m - m) = abs 0 := congrArg (fun t : ℝ => abs t) s7
      _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
  -- 9. proof
  have s9 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (m * x + b - (m * c + b)) < ε)) := by
    intro c hK2
    intro ε
    intro hK4
    -- 9.1. mun:in-subset, from H1, K2
    -- 9.2. thm:product-close a := m, b := c, from K4, 9.1
    have s9_2 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - m) < η ∧ abs (v - c) < η → abs (u * v - m * c) < ε) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := m) (b := c) (ε := ε) hK4)
    -- 9.3. obtain r from line 9.2
    obtain ⟨r, ⟨s9_3a, s9_3b⟩⟩ := s9_2
    -- 9.4. restate 9.3
    have s9_4 : ∀ u : ℝ, ∀ v : ℝ, abs (u - m) < r ∧ abs (v - c) < r → abs (u * v - m * c) < ε := by exact s9_3b
    -- 9.5. transitivity, from 8, 9.3
    have s9_5 : abs (m - m) < r := by exact Eq.trans_lt s8 s9_3a
    -- 9.6. proof
    have s9_6 : ∀ x ∈ D, abs (x - c) < r → abs (m * x + b - (m * c + b)) < ε := by
      intro x hK5
      intro hK6
      -- 9.6.1. mun:in-subset, from H1, K5
      -- 9.6.2. instantiate u := m, v := x in line 9.4, from K6, 9.5, 9.6.1
      have s9_6_2 : abs (m * x - m * c) < ε := by exact (s9_4 m x ⟨s9_5, hK6⟩)
      -- 9.6.3. algebra, from 9.1, 9.6.1
      have s9_6_3 : m * x + b - (m * c + b) = m * x - m * c := by ring1
      -- 9.6.4. substitute
      have c1 : m * x - m * c = m * x + b - (m * c + b) := congrArg (fun t : ℝ => t) s9_6_3.symm
      have row1 : abs (m * x + b - (m * c + b)) < ε := Eq.subst (motive := (fun t : ℝ => abs t < ε)) c1 s9_6_2
      exact row1
    -- 9.7. exhibit, from 9.3, 9.6
    exact ⟨r, ⟨s9_3a, s9_6⟩⟩
  -- 10. D2 f := (the function h on D with h(x) = m·x + b), from 6, 9
  exact ⟨s6, s9⟩

end Parley.Stdlib.Continuity.ContinuousLinear
