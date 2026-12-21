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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.IntervalCentre
public import Parley.Stdlib.Derivatives.IntervalMember
public import Parley.Stdlib.Derivatives.IntervalShrinks

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeLocal

theorem derivative_local (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (r : ℝ) (hH8 : r > 0) (hH9 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D ∩ E) (hH10 : ∀ x ∈ (Set.Ioo (c - r) (c + r) : Set ℝ), f x = g x) (hH11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := by
    intro ε
    intro hA1
    -- 1. D1, from H11
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH11
    -- 2. instantiate ε := ε in line 1, from A1
    have s2 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε) := by exact (s1 ε hA1)
    -- 3. obtain p from line 2
    obtain ⟨p, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2
    -- 4. restate 3
    have s4 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs ((f x - f c) / (x - c) - L) < ε := by exact s3c
    set m : ℝ := min r p with hD6
    -- 5. mun:lt-min z := 0, x := r, y := p, from D6, H8, 3
    have s5 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := r) (y := p))).mpr ⟨hH8, s3a⟩
    -- 6. mun:intersection-subset Y := E, Z := D
    have s6 : E ∩ D ⊆ E := by exact (Parley.Items.Stdlib.Sets.mun_intersection_subset (Y := E) (Z := D))
    -- 7. substitute
    have s7 : D ∩ E ⊆ E := by
      have c1 : E ∩ D = D ∩ E := by exact (Parley.Items.Stdlib.Sets.mun_intersection_commutes (Y := E) (Z := D))
      have row1 : D ∩ E ⊆ E := Eq.subst (motive := (fun t : Set ℝ => t ⊆ E)) c1 s6
      exact row1
    -- 8. mun:subset-transitive, from H9, 7
    have s8 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ E := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (c - r) (c + r) : Set ℝ)) (Y := D ∩ E) (Z := E) hH9 s7)
    -- 9. mun:interval-shrinks D := E, p := r, q := p, from D6, 8
    have s9 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ E := by
      simp only [hD6] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Derivatives.IntervalShrinks.interval_shrinks (D := E) (a := c) (p := r) (q := p) s8); push_cast at h; exact h)
    -- 10. substitute
    have s10 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ E := by
      have c1 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ t)) c1 s9
      exact row1
    -- 11. mun:interval-centre a := c, δ := r, from H8
    have s11 : c ∈ (Set.Ioo (c - r) (c + r) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalCentre.interval_centre (a := c) (δ := r) hH8)
    -- 12. instantiate x := c in H10, from 11
    have s12 : f c = g c := by exact (hH10 c s11)
    -- 13. proof
    have s13 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < m → abs ((g x - g c) / (x - c) - L) < ε := by
      intro x
      intro hA2
      -- 13.1. mun:lt-min z := |x − c|, x := r, y := p, from A2, D6
      have s13_1a : abs (x - c) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := r) (y := p))).mp hA2.2).1
      have s13_1b : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := r) (y := p))).mp hA2.2).2
      -- 13.2. mun:interval-member a := c, δ := r, from 13.1
      have s13_2 : x ∈ (Set.Ioo (c - r) (c + r) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := r) s13_1a)
      -- 13.3. instantiate x := x in H10, from 13.2
      have s13_3 : f x = g x := by exact (hH10 x s13_2)
      -- 13.4. mun:abs-positive x := x − c, from A2
      have s13_4 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 13.5. instantiate x := x in line 4, from A2, 13.1
      have s13_5 : abs ((f x - f c) / (x - c) - L) < ε := by exact (s4 x ⟨hA2.1, s13_1b⟩)
      -- 13.6. substitute f(x) = g(x) (line 13.3) into line 13.5
      have r1609_1 : x - c ≠ 0 := by exact s13_4
      have s13_6 : abs ((g x - f c) / (x - c) - L) < ε := Eq.subst (motive := (fun t : ℝ => abs ((t - f c) / (x - c) - L) < ε)) s13_3 s13_5
      -- 13.7. substitute f(c) = g(c) (line 12) into line 13.6
      have r1613_1 : x - c ≠ 0 := by exact s13_4
      exact Eq.subst (motive := (fun t : ℝ => abs ((g x - t) / (x - c) - L) < ε)) s12 s13_6
    -- 14. exhibit, from 5, 10, 13
    exact ⟨m, ⟨⟨s5, s10⟩, s13⟩⟩
  -- the suffices line. D1 f := g, from G
  exact hG

end Parley.Stdlib.Derivatives.DerivativeLocal
