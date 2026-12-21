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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.IntervalCentre
public import Parley.Stdlib.Derivatives.IntervalMember

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeLinear

theorem derivative_linear (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH2 : Set.MapsTo h D (Set.univ : Set ℝ)) (m : ℝ) (b : ℝ) (c : ℝ) (r : ℝ) (hH7 : r > 0) (hH8 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D) (hH9 : ∀ x ∈ D, h x = m * x + b) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - m) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - m) < ε)) := by
    intro ε
    intro hA1
    -- 1. substitute
    have s1 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ t)) c1 hH8
      exact row1
    -- 2. mun:interval-centre a := c, δ := r, from H7
    have s2 : c ∈ (Set.Ioo (c - r) (c + r) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalCentre.interval_centre (a := c) (δ := r) hH7)
    -- 3. mun:in-subset, from H8, 2
    have s3 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - r) (c + r) : Set ℝ)) (Y := D) (u := c) hH8 s2)
    -- 4. instantiate x := c in H9, from 3
    have s4 : h c = m * c + b := by exact (hH9 c s3)
    -- 5. proof
    have s5 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < r → abs ((h x - h c) / (x - c) - m) < ε := by
      intro x
      intro hA2
      -- 5.1. mun:interval-member a := c, δ := r, from A2
      have s5_1 : x ∈ (Set.Ioo (c - r) (c + r) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := r) hA2.2)
      -- 5.2. mun:in-subset, from H8, 5.1
      have s5_2 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - r) (c + r) : Set ℝ)) (Y := D) (u := x) hH8 s5_1)
      -- 5.3. instantiate x := x in H9, from 5.2
      have s5_3 : h x = m * x + b := by exact (hH9 x s5_2)
      -- 5.4. mun:abs-positive x := x − c, from A2
      have s5_4 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 5.5. algebra, from 5.4
      have s5_5 : (m * x + b - (m * c + b)) / (x - c) - m = 0 := by have hz1 : x - c ≠ 0 := s5_4; field
      -- 5.6. calculation
      have r635_1 : x - c ≠ 0 := by exact s5_4
      calc abs ((h x - h c) / (x - c) - m) = abs ((m * x + b - h c) / (x - c) - m) := congrArg (fun t : ℝ => abs ((t - h c) / (x - c) - m)) s5_3
        _ = abs ((m * x + b - (m * c + b)) / (x - c) - m) := congrArg (fun t : ℝ => abs ((m * x + b - t) / (x - c) - m)) s4
        _ = abs 0 := congrArg (fun t : ℝ => abs t) s5_5
        _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
        _ < ε := hA1
    -- 6. exhibit, from H7, 1, 5
    exact ⟨r, ⟨⟨hH7, s1⟩, s5⟩⟩
  -- the suffices line. D1 f := h, L := m, from G
  exact hG

end Parley.Stdlib.Derivatives.DerivativeLinear
