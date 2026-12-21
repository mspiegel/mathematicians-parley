module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalPoint

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeQuotientRight

theorem derivative_quotient_right (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (e : ℝ) (r : ℝ) (hH7 : e > 0) (hH8 : r > 0) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (∃ x ∈ D, ((0 < abs (x - c) ∧ abs (x - c) < r) ∧ c < x) ∧ abs ((f x - f c) / (x - c) - L) < e) := by
  -- 1. D1, from H9
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH9
  -- 2. instantiate ε := e in line 1, from H7
  have s2 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < e) := by exact (s1 e hH7)
  -- 3. obtain p from line 2
  obtain ⟨p, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2
  set m : ℝ := min p r with hD6
  -- 4. mun:lt-min z := 0, x := p, y := r, from D6, H8, 3
  have s4 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := r))).mpr ⟨s3a, hH8⟩
  set x₁ : ℝ := c + m / 2 with hD7
  -- 5. mun:punctured-interval-point a := c, from D7, 4
  have s5 : 0 < abs (x₁ - c) ∧ abs (x₁ - c) < m := ⟨by
    simp only [hD7] at ⊢
    exact ((Parley.Stdlib.Limits.PuncturedIntervalPoint.punctured_interval_point (a := c) (m := m) s4)).1, by
    simp only [hD7] at ⊢
    exact ((Parley.Stdlib.Limits.PuncturedIntervalPoint.punctured_interval_point (a := c) (m := m) s4)).2⟩
  -- 6. mun:lt-min z := |x₁ − c|, x := p, y := r, from D6, 5
  have s6a : abs (x₁ - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - c)) (x := p) (y := r))).mp s5.2).1
  have s6b : abs (x₁ - c) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - c)) (x := p) (y := r))).mp s5.2).2
  -- 7. mun:abs-difference-lt x := x₁, δ := p, from 6
  have s7 : c - p < x₁ ∧ x₁ < c + p := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x₁) (c := c) (δ := p))).mp s6a).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x₁) (c := c) (δ := p))).mp s6a).2⟩
  -- 8. def:open-interval a := c − p, b := c + p, from 7
  have s8 : x₁ ∈ (Set.Ioo (c - p) (c + p) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x₁) (a := c - p) (b := c + p))).mpr ⟨⟨by trivial, s7.1⟩, s7.2⟩
  -- 9. mun:in-subset, from 3, 8
  have s9 : x₁ ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - p) (c + p) : Set ℝ)) (Y := D) (u := x₁) s3b s8)
  -- 10. substitute
  have s10 : x₁ ∈ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
    have row1 : x₁ ∈ D := Eq.subst (motive := (fun t : Set ℝ => x₁ ∈ t)) c1 s9
    exact row1
  -- 11. instantiate x := x₁ in line 3, from 5, 6
  have s11 : abs ((f x₁ - f c) / (x₁ - c) - L) < e := by exact (s3c x₁ ⟨s5.1, s6a⟩)
  -- 12. inequalities
  have s12 : 0 < m / 2 := by linarith only [s4]
  -- 13. inequalities
  have s13 : c < c + m / 2 := by linarith only [s12]
  -- 14. substitute
  have s14 : c < x₁ := by
    have c1 : c + m / 2 = x₁ := congrArg (fun t : ℝ => t) hD7.symm
    have row1 : c < x₁ := Eq.subst (motive := (fun t : ℝ => c < t)) c1 s13
    exact row1
  -- 15. join 5, 6
  have s15 : 0 < abs (x₁ - c) ∧ abs (x₁ - c) < r := ⟨s5.1, s6b⟩
  -- 16. exhibit, from 10, 11, 14, 15
  exact ⟨x₁, s10, ⟨⟨⟨s15.1, s15.2⟩, s14⟩, s11⟩⟩

end Parley.Stdlib.Derivatives.DerivativeQuotientRight
