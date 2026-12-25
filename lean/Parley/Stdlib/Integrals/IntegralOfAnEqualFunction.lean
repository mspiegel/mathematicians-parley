module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Integrals
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Sums.StepEnds

/-! Written from corpus/stdlib/integrals.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Integrals.IntegralOfAnEqualFunction

theorem integral_of_an_equal_function (a : ℝ) (b : ℝ) (D : Set ℝ) (hH3 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH4 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH5 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH6 : Set.MapsTo g E (Set.univ : Set ℝ)) (hH7 : (Set.Icc a b : Set ℝ) ⊆ D) (hH8 : (Set.Icc a b : Set ℝ) ⊆ E) (hH9 : ∀ u ∈ (Set.Icc a b : Set ℝ), f u = g u) (I : ℝ) (hH11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ E) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ D) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) := by
  -- 1. D2 f := g, from H11
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ E) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε)))) := hH11
  -- 2. mun:function-domain
  have s2 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 3. substitute the domain of f = D (line 2) into H7
  have s3 : (Set.Icc a b : Set ℝ) ⊆ D := by exact hH7
  -- 4. mun:interval-real
  have s4 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 5. proof
  have s5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ D) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε)))) := by
    intro ε
    intro hK2
    -- 5.1. instantiate ε := ε in line 1, from K2
    have s5_1 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ E) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))) := by exact (s1 ε hK2)
    -- 5.2. obtain δ from line 5.1
    obtain ⟨δ, ⟨⟨s5_2a, s5_2b⟩, s5_2c⟩⟩ := s5_1
    -- 5.3. proof
    have s5_3 : ∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε)) := by
      intro n hK3
      intro x hK4
      intro t hK5
      intro hK6
      -- 5.3.1. instantiate x := x, t := t in line 5.2, from K4, K5, K6
      have s5_3_1 : abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε := by exact ((s5_2c n hK3) x hK4 t hK5 hK6)
      -- 5.3.2. proof
      -- what this block shows, Lean's types give
      -- 5.3.3. proof
      -- what this block shows, Lean's types give
      -- 5.3.4. proof
      have s5_3_4 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → f (t k) * (x k - x (k - 1)) = g (t k) * (x k - x (k - 1)) := by
        intro k hK9
        have hK9_bounds := Finset.mem_Icc.mp hK9
        -- 5.3.4.1. mun:function-value f := t, x := k, from K9
        have s5_3_4_1 : t k ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.Icc (1 : ℤ) n : Set ℤ)) (E := (Set.Icc a b : Set ℝ)) (f := t) (x := k) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using hK9) hK5)
        -- 5.3.4.2. instantiate u := t(k) in H9, from 5.3.4.1
        have s5_3_4_2 : f (t k) = g (t k) := by exact (hH9 (t k) s5_3_4_1)
        -- 5.3.4.3. substitute f(t(k)) = g(t(k)) (line 5.3.4.2)
        exact congrArg (fun u : ℝ => u * (x k - x (k - 1))) s5_3_4_2
      -- 5.3.5. proof
      -- what this block shows, Lean's types give
      -- 5.3.6. mun:sum-termwise a := 1, b := n, from 5.3.3, 5.3.4, 5.3.5
      have s5_3_6 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => f (t k) * (x k - x (k - 1)))) (u := (fun k : ℤ => g (t k) * (x k - x (k - 1)))) (a := (1 : ℤ)) (b := n) s5_3_4)
      -- 5.3.7. substitute Σ(k = 1 to n) f(t(k))·(x(k) − x(k − 1)) = Σ(k = 1 to n) g(t(k))·(x(k) − x(k − 1)) (line 5.3.6) into line 5.3.1
      exact Eq.subst (motive := (fun u : ℝ => abs (u - I) < ε)) s5_3_6.symm s5_3_1
    -- 5.4. exhibit, from 3, 5.2, 5.3
    exact ⟨δ, ⟨⟨s5_2a, s3⟩, s5_3⟩⟩
  -- 6. D2, from 5
  exact s5

end Parley.Stdlib.Integrals.IntegralOfAnEqualFunction
