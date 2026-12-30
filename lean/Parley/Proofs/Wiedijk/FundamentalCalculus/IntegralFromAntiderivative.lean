module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Integrals
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.SumCloseToChange
public import Parley.Stdlib.Continuity.UniformlyContinuous

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralFromAntiderivative

lemma integral_from_antiderivative (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (F : ℝ → ℝ) (hH6 : Set.MapsTo F (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH7 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) (hH8 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((F d - F x) / (d - x) - f x) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - (F b - F a)) < ε))))) := by
  -- 1. inequalities
  have s1 : b - a < b - a + 1 := by linarith
  -- 2. inequalities
  have s2 : 0 ≤ b - a := by linarith only [hH3]
  -- 3. transitivity, from 1, 2
  have s3 : 0 < b - a + 1 := by exact lt_of_le_of_lt s2 s1
  -- 4. inequalities
  have s4 : b - a + 1 ≠ 0 := ne_of_gt (by linarith only [s3])
  -- 5. mun:function-domain
  have s5 : (Set.Icc a b : Set ℝ) = (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.Icc a b : Set ℝ)) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 6. proof
  have s6 : ∀ x ∈ (Set.Icc a b : Set ℝ), x ∈ (Set.Icc a b : Set ℝ) := by
    intro x hK1
    -- 6.1. substitute the domain of f = [a, b] (line 5) into K1
    exact hK1
  -- 7. def:subset, from 6
  have s7 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Icc a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)))).mpr s6
  -- 8. proof
  have s8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ p : ℤ → ℝ, Set.MapsTo p (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((p 0 = a ∧ p n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → p (k - 1) ≤ t k ∧ t k ≤ p k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (F b - F a)) < ε)))) := by
    intro ε
    intro hK3
    set! η : ℝ := ε / (b - a + 1) with hD4
    -- 8.1. mun:quotient-positive x := ε, y := b − a + 1, from D4, K3, 3
    have s8_1 : η > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := b - a + 1) hK3 s3)
    -- 8.2. obtain δ: thm:uniformly-continuous ε := η, from H3, H5, 8.1
    obtain ⟨δ, ⟨s8_2a, s8_2b⟩⟩ := (Parley.Stdlib.Continuity.UniformlyContinuous.uniformly_continuous (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5 (ε := η) s8_1)
    -- 8.3. proof
    have s8_3 : ∀ n : ℤ, 0 < n → (∀ p : ℤ → ℝ, Set.MapsTo p (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((p 0 = a ∧ p n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ p k - p (k - 1) ∧ p k - p (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → p (k - 1) ≤ t k ∧ t k ≤ p k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (p k - p (k - 1)) : ℝ)) - (F b - F a)) < ε)) := by
      intro n hK4
      intro p hK5
      intro t hK6
      intro hK7
      -- 8.3.1. mun:less-scaled x := b − a, y := b − a + 1, c := η, from 1, 8.1
      have s8_3_1 : η * (b - a) < η * (b - a + 1) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := b - a) (y := b - a + 1) (c := η) s8_1)).mp s1
      -- 8.3.2. algebra, from D4, 4
      have s8_3_2 : η * (b - a + 1) = ε := by
        simp only [hD4] at ⊢
        have hz1 : b - a + 1 ≠ 0 := s4; field
      -- 8.3.3. transitivity, from 8.3.1, 8.3.2
      have s8_3_3 : η * (b - a) < ε := by exact LT.lt.trans_eq s8_3_1 s8_3_2
      -- 8.3.4. lem:sum-close-to-change, from H7, H8, K7, 8.2, 8.3.3
      exact (Parley.Proofs.Wiedijk.FundamentalCalculus.SumCloseToChange.sum_close_to_change (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) (F := F) (Set.mapsTo_univ _ _) hH7 hH8 (η := η) (δ := δ) s8_2b (n := n) hK4 (p := p) hK5 (t := t) hK6 hK7.1 hK7.2 (ε := ε) s8_3_3)
    -- 8.4. exhibit, from 7, 8.2, 8.3
    exact ⟨δ, ⟨⟨s8_2a, s7⟩, s8_3⟩⟩
  -- 9. def:has-integral I := F(b) − F(a), from 8
  exact s8

end Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralFromAntiderivative
