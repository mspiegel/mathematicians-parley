module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sequences

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.LimitLaterStart

theorem limit_later_start (x : ℤ → ℝ) (L : ℝ) (K : ℤ) (hH3 : 0 < K) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (x (a + K) - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε))) := by
  -- 1. D1 x := (n ∈ ℕ ↦ x(n + K)), from H4
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x (n + K) - L) < ε)) := hH4
  -- 2. proof
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε)) := by
    intro ε
    intro hA1
    -- 2.1. instantiate ε := ε in line 1, from A1
    have s2_1 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x (n + K) - L) < ε) := by exact (s1 ε hA1)
    -- 2.2. obtain M from line 2.1
    obtain ⟨M, s2_2a, s2_2b⟩ := s2_1
    -- 2.3. proof
    have s2_3 : ∀ n : ℤ, 0 < n → n ≥ M + K → abs (x n - L) < ε := by
      intro n hK2
      intro hA2
      -- 2.3.1. inequalities
      have s2_3_1 : n - K ≥ M := by linarith only [hA2]
      -- 2.3.2. inequalities, from 2.2
      have s2_3_2 : M > 0 := by linarith only [s2_2a]
      -- 2.3.3. transitivity, from 2.3.1, 2.3.2
      have s2_3_3 : n - K > 0 := by exact lt_of_lt_of_le s2_3_2 s2_3_1
      -- 2.3.4. mun:pos-int-nat m := n − K, from 2.3.3
      have s2_3_4 : 0 < n - K := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := n - K) s2_3_3)
      -- 2.3.5. instantiate n := n − K in line 2.2, from 2.3.1, 2.3.4
      have s2_3_5 : abs (x (n - K + K) - L) < ε := by exact (s2_2b (n - K) s2_3_4 s2_3_1)
      -- 2.3.6. algebra
      have s2_3_6 : n - K + K = n := by ring1
      -- 2.3.7. substitute n − K + K = n (line 2.3.6) into line 2.3.5
      exact Eq.subst (motive := (fun t : ℤ => abs (x t - L) < ε)) s2_3_6 s2_3_5
    -- 2.4. exhibit, from 2.3
    exact ⟨M + K, add_pos (s2_2a) (hH3), s2_3⟩
  -- 3. D1, from 2
  exact s2

end Parley.Stdlib.Sequences.LimitLaterStart
