module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sequences

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.LimitSubsequence

theorem limit_subsequence (x : ℤ → ℝ) (s : ℤ → ℤ) (hH2 : Set.MapsTo s {n : ℤ | 0 < n} {n : ℤ | 0 < n}) (L : ℝ) (hH4 : ∀ n : ℤ, 0 < n → n ≤ s n) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (x (s a) - L) < ε))) := by
  -- 1. D1, from H5
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε)) := hH5
  -- 2. proof
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x (s n) - L) < ε)) := by
    intro ε
    intro hA1
    -- 2.1. instantiate ε := ε in line 1, from A1
    have s2_1 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε) := by exact (s1 ε hA1)
    -- 2.2. obtain N from line 2.1
    obtain ⟨N, s2_2a, s2_2b⟩ := s2_1
    -- 2.3. proof
    have s2_3 : ∀ n : ℤ, 0 < n → n ≥ N → abs (x (s n) - L) < ε := by
      intro n hK2
      intro hA2
      -- 2.3.1. membership, from H2
      have s2_3_1 : 0 < s n := hH2 hK2
      -- 2.3.2. instantiate n := n in H4
      have s2_3_2 : n ≤ s n := by exact (hH4 n hK2)
      -- 2.3.3. transitivity, from A2, 2.3.2
      have s2_3_3 : N ≤ s n := by exact le_trans hA2 s2_3_2
      -- 2.3.4. instantiate n := s(n) in line 2.2, from 2.3.1, 2.3.3
      exact (s2_2b (s n) s2_3_1 s2_3_3)
    -- 2.4. exhibit, from 2.3
    exact ⟨N, s2_2a, s2_3⟩
  -- 3. D1 x := (n ∈ ℕ ↦ x(s(n))), from 2
  exact s2

end Parley.Stdlib.Sequences.LimitSubsequence
