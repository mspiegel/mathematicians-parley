module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Integrals
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Sums.StepEnds

/-! Written from corpus/stdlib/integrals.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Integrals.ShorterDivision

theorem shorter_division (a : ℝ) (b : ℝ) (n : ℤ) (hH3 : 0 < n) (p : ℤ → ℝ) (hH4 : Set.MapsTo p (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ)) (δ : ℝ) (γ : ℝ) (hH7 : δ ≤ γ) (hH8 : (p 0 = a ∧ p n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ)) :
    ((p 0 = a ∧ p n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < γ)) := by
  -- 1. D1 x := p, from H8
  have s1 : (p 0 = a ∧ p n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ) := ⟨⟨hH8.1.1, hH8.1.2⟩, hH8.2⟩
  -- 2. mun:interval-real
  have s2 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 3. proof
  have s3 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < γ := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 3.1. instantiate k := k in line 1, from K1
    have s3_1 : 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ := by exact (s1.2 k hK1)
    -- 3.2. mun:step-ends, from K1
    have s3_2a : k ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.StepEnds.step_ends (n := n) hH3 (k := k) hK1).1
    have s3_2b : k - 1 ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.StepEnds.step_ends (n := n) hH3 (k := k) hK1).2
    -- 3.3. mun:in-subset, from 2
    have r224_1 : p k ∈ (Set.Icc a b : Set ℝ) := hH4 (Finset.mem_Icc.mp s3_2a)
    -- 3.4. mun:in-subset, from 2
    have r228_1 : p (k - 1) ∈ (Set.Icc a b : Set ℝ) := hH4 (Finset.mem_Icc.mp s3_2b)
    -- 3.5. transitivity, from H7, 3.1
    have s3_5 : p k - p (k - 1) < γ := by exact lt_of_lt_of_le s3_1.2 hH7
    -- 3.6. join 3.1, 3.5
    exact ⟨s3_1.1, s3_5⟩
  -- 4. D1 x := p, δ := γ, from 1, 3
  exact ⟨⟨s1.1.1, s1.1.2⟩, s3⟩

end Parley.Stdlib.Integrals.ShorterDivision
