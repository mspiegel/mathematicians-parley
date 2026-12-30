module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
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
public import Parley.Stdlib.Derivatives.IntervalMember
public import Parley.Stdlib.Derivatives.IntervalShrinks

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeFromSquareBound

theorem derivative_from_square_bound (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH3 : c ∈ D) (L : ℝ) (r : ℝ) (hH6 : r > 0) (hH7 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D) (hH8 : ∀ x ∈ D, 0 < abs (x - c) ∧ abs (x - c) < r → abs (f x - f c - L * (x - c)) ≤ (x - c) ^ 2) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) := by
  -- 1. mun:in-subset, from H1, H3
  -- 2. membership, from H2, H3
  -- 3. proof
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by
    intro ε
    intro hA1
    set! m : ℝ := min r ε with hD6
    -- 3.1. mun:lt-min z := 0, x := r, y := ε, from A1, D6, H6
    have s3_1 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := r) (y := ε))).mpr ⟨hH6, hA1⟩
    -- 3.2. mun:interval-shrinks a := c, p := r, q := ε, from D6, H1, H7, 1
    have s3_2 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D := by exact (Parley.Stdlib.Derivatives.IntervalShrinks.interval_shrinks (D := D) hH1 (a := c) (p := r) (q := ε) hH7)
    -- 3.3. substitute
    have s3_3 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D := by exact s3_2
      exact row1
    -- 3.4. proof
    have s3_4 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < m → abs ((f x - f c) / (x - c) - L) < ε := by
      intro x
      intro hA2
      -- 3.4.1. mun:lt-min z := |x − c|, x := r, y := ε, from A2, D6, 1
      have s3_4_1a : abs (x - c) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := r) (y := ε))).mp hA2.2).1
      have s3_4_1b : abs (x - c) < ε := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := r) (y := ε))).mp hA2.2).2
      -- 3.4.2. mun:interval-member a := c, δ := m, from A2, 1
      have s3_4_2 : x ∈ (Set.Ioo (c - m) (c + m) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := m) hA2.2)
      -- 3.4.3. mun:in-subset, from 3.2, 3.4.2
      have s3_4_3 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - m) (c + m) : Set ℝ)) (Y := D) (u := x) s3_2 s3_4_2)
      -- 3.4.4. membership, from H2, 3.4.3
      -- 3.4.5. mun:abs-positive x := x − c, from A2, 1
      have s3_4_5 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 3.4.6. instantiate x := x in H8, from A2, 3.4.1, 3.4.3
      have s3_4_6 : abs (f x - f c - L * (x - c)) ≤ (x - c) ^ 2 := by exact (hH8 x s3_4_3 ⟨hA2.1, s3_4_1a⟩)
      -- 3.4.7. algebra, from 3.4.5
      have s3_4_7 : (f x - f c) / (x - c) - L = (f x - f c - L * (x - c)) / (x - c) := by have hz1 : x - c ≠ 0 := s3_4_5; field
      -- 3.4.8. mun:abs-square x := x − c, from 1
      have s3_4_8 : abs (x - c) ^ 2 = (x - c) ^ 2 := by exact (Parley.Items.Stdlib.Numbers.mun_abs_square (x := x - c))
      -- 3.4.9. calculation
      have r5819_1 : x - c ≠ 0 := by exact s3_4_5
      calc abs ((f x - f c) / (x - c) - L) = abs ((f x - f c - L * (x - c)) / (x - c)) := congrArg (fun t : ℝ => abs t) s3_4_7
        _ = abs (f x - f c - L * (x - c)) / abs (x - c) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_quotient (x := f x - f c - L * (x - c)) (y := x - c) r5819_1)
        _ ≤ (x - c) ^ 2 / abs (x - c) := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := abs (f x - f c - L * (x - c))) (y := (x - c) ^ 2) (c := abs (x - c)) s3_4_6 hA2.1)
        _ = abs (x - c) ^ 2 / abs (x - c) := congrArg (fun t : ℝ => t / abs (x - c)) s3_4_8.symm
        _ = abs (x - c) := by have hz1 : abs (x - c) ≠ 0 := abs_ne_zero.mpr r5819_1; field
        _ < ε := s3_4_1b
    -- 3.5. exhibit, from 3.1, 3.3, 3.4
    exact ⟨m, ⟨⟨s3_1, s3_3⟩, s3_4⟩⟩
  -- 4. D1, from 3
  exact s3

end Parley.Stdlib.Derivatives.DerivativeFromSquareBound
