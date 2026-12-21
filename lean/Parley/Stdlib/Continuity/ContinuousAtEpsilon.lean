module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousAtEpsilon

theorem continuous_at_epsilon (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH4 : c ∈ D ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε))) := by
  -- 1. D1, from H4
  have s1a : c ∈ D := hH4.1
  have s1b : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε)) := hH4.2
  -- 2. substitute
  have s2 : c ∈ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
    have row1 : c ∈ D := Eq.subst (motive := (fun t : Set ℝ => c ∈ t)) c1 s1a
    exact row1
  -- 3. def:limit a := c, L := f(c), from 1
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε)) := s1b
  -- 4. proof
  intro ε
  intro hK2
  -- 4.1. instantiate ε := ε in line 3, from K2
  have s4_1 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε) := by exact (s3 ε hK2)
  -- 4.2. obtain p from line 4.1
  obtain ⟨p, ⟨⟨s4_2a, s4_2b⟩, s4_2c⟩⟩ := s4_1
  -- 4.3. restate 4.2
  have s4_3 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs (f x - f c) < ε := by exact s4_2c
  -- 4.4. proof
  have s4_4 : ∀ x ∈ D, abs (x - c) < p → abs (f x - f c) < ε := by
    intro x hK3
    intro hK4
    -- 4.4.1. mun:in-subset, from H1, K3
    -- 4.4.2. axi:excluded-middle P := x = c
    have s4_4_2 : x = c ∨ x ≠ c := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x = c))
    -- 4.4.3. cases, from 4.4.2
    rcases s4_4_2 with hC1 | hC2
    · skip
      -- 4.4.3.1. calculation
      have s4_4_3_1 : f x - f c = 0 := by
        calc f x - f c = f c - f c := congrArg (fun t : ℝ => f t - f c) hC1
          _ = 0 := by ring1
      -- 4.4.3.2. calculation
      have s4_4_3_2 : abs (f x - f c) = 0 := by
        calc abs (f x - f c) = abs 0 := congrArg (fun t : ℝ => abs t) s4_4_3_1
          _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
      -- 4.4.3.3. transitivity, from 4.4.3.2, K2
      exact Eq.trans_lt s4_4_3_2 hK2
    · skip
      -- 4.4.3.4. algebra, from C2, 4.4.1
      have s4_4_3_4 : x - c ≠ 0 := by intro h; exact hC2 (by linear_combination h)
      -- 4.4.3.5. mun:abs-positive x := x − c, from 4.4.1, 4.4.3.4
      have s4_4_3_5 : 0 < abs (x - c) := by
        have hI : abs (x - c) > 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mp (by exact_mod_cast s4_4_3_4))
        exact hI
      -- 4.4.3.6. instantiate x := x in line 4.3, from K4, 4.4.1, 4.4.3.5
      exact (s4_3 x ⟨s4_4_3_5, hK4⟩)
  -- 4.5. exhibit, from 4.2, 4.4
  exact ⟨p, ⟨s4_2a, s4_4⟩⟩

end Parley.Stdlib.Continuity.ContinuousAtEpsilon
