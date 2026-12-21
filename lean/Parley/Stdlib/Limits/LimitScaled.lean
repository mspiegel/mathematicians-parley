module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.BoundedTimesSmall
public import Parley.Stdlib.Limits.PuncturedIntervalMember

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitScaled

theorem limit_scaled (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (a : ℝ) (L : ℝ) (c : ℝ) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (((fun _ : ℝ => (c : ℝ)) * f) x - c * L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (((fun _ : ℝ => (c : ℝ)) * f) x - c * L) < ε)) := by
    intro ε
    intro hA1
    -- 1. mun:abs-nonneg x := c
    have s1 : abs c ≥ 0 := by
      have hI : abs c ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (c : ℂ))))
      exact hI
    set d : ℝ := abs c + 1 with hD2
    -- 2. inequalities, from D2, 1
    have s2 : d > 0 := by linarith only [s1, hD2]
    -- 3. inequalities, from D2
    have s3 : abs c < d := by linarith only [hD2]
    -- 4. mun:quotient-positive x := ε, y := d, from A1, 2
    have s4 : ε / d > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := d) hA1 s2)
    -- 5. def:limit, from H6
    have s5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε)) := hH6
    -- 6. instantiate ε := ε/d in line 5, from 4
    have r563_1 : d ≠ 0 := ne_of_gt (by linarith only [s2])
    have s6 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε / d) := by exact (s5 (ε / d) s4)
    -- 7. obtain p from line 6
    obtain ⟨p, ⟨⟨s7a, s7b⟩, s7c⟩⟩ := s6
    -- 8. restate 7
    have s8 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := by exact s7b
    -- 9. substitute
    have s9 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_domain (X := D) (f := f) (c := c)).symm
      have row1 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ t)) c1 s8
      exact row1
    -- 10. restate 7
    have s10 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < p → abs (f x - L) < ε / d := by exact s7c
    -- 11. proof
    have s11 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < p → abs (((fun _ : ℝ => (c : ℝ)) * f) x - c * L) < ε := by
      intro x
      intro hA2
      -- 11.1. mun:punctured-interval-member δ := p, from A2
      have s11_1 : x ∈ (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := a) (δ := p) hA2)
      -- 11.2. mun:in-subset, from 8, 11.1
      have s11_2 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ)) (Y := D) (u := x) s8 s11_1)
      -- 11.3. substitute
      have s11_3 : x ∈ D := by
        have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
        have row1 : x ∈ D := Eq.subst (motive := (fun t : Set ℝ => x ∈ t)) c1 s11_2
        exact row1
      -- 11.4. instantiate x := x in line 10, from A2
      have r597_1 : d ≠ 0 := ne_of_gt (by linarith only [s2])
      have s11_4 : abs (f x - L) < ε / d := by exact (s10 x hA2)
      -- 11.5. mun:bounded-times-small C := c, u := f(x) − L, K := d, d := ε/d, from 2, 3, 11.4
      have s11_5 : abs (c * (f x - L)) < d * (ε / d) := by exact (Parley.Stdlib.Limits.BoundedTimesSmall.bounded_times_small (C := c) (u := f x - L) (K := d) (d := ε / d) s2 s3 s11_4)
      -- 11.6. mun:number-times-function-value, from 11.3
      have s11_6 : ((fun _ : ℝ => (c : ℝ)) * f) x = c * f x := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_value (f := f) (X := D) (x := x) (c := c) s11_3)
      -- 11.7. algebra
      have s11_7 : c * f x - c * L = c * (f x - L) := by ring1
      -- 11.8. calculation
      have r612_1 : d ≠ 0 := ne_of_gt (by linarith only [s2])
      calc abs (((fun _ : ℝ => (c : ℝ)) * f) x - c * L) = abs (c * f x - c * L) := congrArg (fun t : ℝ => abs (t - c * L)) s11_6
        _ = abs (c * (f x - L)) := congrArg (fun t : ℝ => abs t) s11_7
        _ < d * (ε / d) := s11_5
        _ = ε := by have hz1 : d ≠ 0 := r612_1; field
    -- 12. exhibit, from 7, 9, 11
    exact ⟨p, ⟨⟨s7a, s9⟩, s11⟩⟩
  -- the suffices line. def:limit f := c·f, L := c·L, from G
  exact hG

end Parley.Stdlib.Limits.LimitScaled
