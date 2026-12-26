module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Integrals.IntegralOrder

/-! Written from corpus/stdlib/integrals.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Integrals.IntegralUnique

theorem integral_unique (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (D : Set ℝ) (hH4 : D ⊆ (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ D) (f : ℝ → ℝ) (hH6 : Set.MapsTo f D (Set.univ : Set ℝ)) (I : ℝ) (J : ℝ) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ D) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) (hH10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ D) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - J) < ε))))) :
    I = J := by
  -- 1. proof
  have s1 : ∀ u ∈ (Set.Icc a b : Set ℝ), f u ≤ f u := by
    intro u hK1
    -- 1.1. membership, from H6
    have r517_1 : u ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := u) hH5 hK1)
    -- 1.2. inequalities
    linarith
  -- 2. thm:integral-order E := D, g := f, from H3, H4, H5, H9, H10, 1
  have s2 : I ≤ J := by exact (Parley.Stdlib.Integrals.IntegralOrder.integral_order (a := a) (b := b) hH3 (D := D) hH4 (E := D) hH4 hH5 hH5 (f := f) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) s1 (I := I) (J := J) hH9 hH10)
  -- 3. thm:integral-order E := D, g := f, I := J, J := I, from H3, H4, H5, H9, H10, 1
  have s3 : J ≤ I := by exact (Parley.Stdlib.Integrals.IntegralOrder.integral_order (a := a) (b := b) hH3 (D := D) hH4 (E := D) hH4 hH5 hH5 (f := f) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) s1 (I := J) (J := I) hH10 hH9)
  -- 4. antisymmetry, from 2, 3
  exact le_antisymm s2 s3

end Parley.Stdlib.Integrals.IntegralUnique
