module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeQuotientLeft

theorem derivative_quotient_left (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (e : ℝ) (r : ℝ) (hH7 : e > 0) (hH8 : r > 0) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (∃ x ∈ D, ((0 < abs (x - c) ∧ abs (x - c) < r) ∧ x < c) ∧ abs ((f x - f c) / (x - c) - L) < e) := by
  -- 1. D1, from H9
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH9
  -- 2. instantiate ε := e in line 1, from H7
  have s2 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < e) := by exact (s1 e hH7)
  -- 3. obtain p from line 2
  obtain ⟨p, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2
  set m : ℝ := min p r with hD6
  -- 4. mun:lt-min z := 0, x := p, y := r, from D6, H8, 3
  have s4 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := r))).mpr ⟨s3a, hH8⟩
  set x₁ : ℝ := c - m / 2 with hD7
  -- 5. inequalities
  have s5 : 0 < m / 2 := by linarith only [s4]
  -- 6. inequalities
  have s6 : m / 2 < m := by linarith only [s5]
  -- 7. algebra, from D7
  have s7 : x₁ - c = -(m / 2) := by
    simp only [hD7] at ⊢
    ring1
  -- 8. calculation
  have r2606_1 : 0 ≤ m / 2 := by linarith only [s5]
  have s8 : abs (x₁ - c) = m / 2 := by
    calc abs (x₁ - c) = abs (-(m / 2)) := congrArg (fun t : ℝ => abs t) s7
      _ = abs (m / 2) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := m / 2))
      _ = m / 2 := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := m / 2)) r2606_1
  -- 9. transitivity, from 5, 8
  have s9 : 0 < abs (x₁ - c) := by exact LT.lt.trans_eq s5 s8.symm
  -- 10. transitivity, from 8, 6
  have s10 : abs (x₁ - c) < m := by exact Eq.trans_lt s8 s6
  -- 11. mun:lt-min z := |x₁ − c|, x := p, y := r, from D6, 10
  have s11a : abs (x₁ - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - c)) (x := p) (y := r))).mp s10).1
  have s11b : abs (x₁ - c) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - c)) (x := p) (y := r))).mp s10).2
  -- 12. mun:abs-difference-lt x := x₁, δ := p, from 11
  have s12 : c - p < x₁ ∧ x₁ < c + p := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x₁) (c := c) (δ := p))).mp s11a).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x₁) (c := c) (δ := p))).mp s11a).2⟩
  -- 13. def:open-interval a := c − p, b := c + p, from 12
  have s13 : x₁ ∈ (Set.Ioo (c - p) (c + p) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x₁) (a := c - p) (b := c + p))).mpr ⟨⟨by trivial, s12.1⟩, s12.2⟩
  -- 14. mun:in-subset, from 3, 13
  have s14 : x₁ ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - p) (c + p) : Set ℝ)) (Y := D) (u := x₁) s3b s13)
  -- 15. substitute
  have s15 : x₁ ∈ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
    have row1 : x₁ ∈ D := Eq.subst (motive := (fun t : Set ℝ => x₁ ∈ t)) c1 s14
    exact row1
  -- 16. instantiate x := x₁ in line 3, from 9, 11
  have s16 : abs ((f x₁ - f c) / (x₁ - c) - L) < e := by exact (s3c x₁ ⟨s9, s11a⟩)
  -- 17. inequalities
  have s17 : c - m / 2 < c := by linarith only [s5]
  -- 18. substitute
  have s18 : x₁ < c := by
    have c1 : c - m / 2 = x₁ := congrArg (fun t : ℝ => t) hD7.symm
    have row1 : x₁ < c := Eq.subst (motive := (fun t : ℝ => t < c)) c1 s17
    exact row1
  -- 19. join 9, 11
  have s19 : 0 < abs (x₁ - c) ∧ abs (x₁ - c) < r := ⟨s9, s11b⟩
  -- 20. exhibit, from 15, 16, 18, 19
  exact ⟨x₁, s15, ⟨⟨⟨s19.1, s19.2⟩, s18⟩, s16⟩⟩

end Parley.Stdlib.Derivatives.DerivativeQuotientLeft
