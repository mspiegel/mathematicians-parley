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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sequences

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.LimitSqueeze

theorem limit_squeeze (a : ℤ → ℝ) (b : ℤ → ℝ) (c : ℤ → ℝ) (L : ℝ) (K : ℤ) (hH5 : 0 < K) (hH6 : ∀ n : ℤ, 0 < n → n ≥ K → a n ≤ b n) (hH7 : ∀ n : ℤ, 0 < n → n ≥ K → b n ≤ c n) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε))) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (c n - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - L) < ε)) := by
    intro ε
    intro hA1
    -- 1. D1 x := a, from H8
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε)) := hH8
    -- 2. D1 x := c, from H9
    have s2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (c n - L) < ε)) := hH9
    -- 3. instantiate ε := ε in line 1, from A1
    have s3 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε) := by exact (s1 ε hA1)
    -- 4. instantiate ε := ε in line 2, from A1
    have s4 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (c n - L) < ε) := by exact (s2 ε hA1)
    -- 5. obtain P from line 3
    obtain ⟨P, s5a, s5b⟩ := s3
    -- 6. obtain Q from line 4
    obtain ⟨Q, s6a, s6b⟩ := s4
    -- 7. inequalities, from H5, 6
    have s7 : P + Q + K ≥ P := by linarith only [hH5, s6a]
    -- 8. inequalities, from H5, 5
    have s8 : P + Q + K ≥ Q := by linarith only [hH5, s5a]
    -- 9. inequalities, from 5, 6
    have s9 : P + Q + K ≥ K := by linarith only [s5a, s6a]
    -- 10. proof
    have s10 : ∀ n : ℤ, 0 < n → n ≥ P + Q + K → abs (b n - L) < ε := by
      intro n hK2
      intro hA2
      -- 10.1. transitivity, from A2, 7
      have s10_1 : n ≥ P := by exact le_trans s7 hA2
      -- 10.2. transitivity, from A2, 8
      have s10_2 : n ≥ Q := by exact le_trans s8 hA2
      -- 10.3. transitivity, from A2, 9
      have s10_3 : n ≥ K := by exact le_trans s9 hA2
      -- 10.4. instantiate n := n in line 5, from 10.1
      have s10_4 : abs (a n - L) < ε := by exact (s5b n hK2 s10_1)
      -- 10.5. instantiate n := n in line 6, from 10.2
      have s10_5 : abs (c n - L) < ε := by exact (s6b n hK2 s10_2)
      -- 10.6. instantiate n := n in H6, from 10.3
      have s10_6 : a n ≤ b n := by exact (hH6 n hK2 s10_3)
      -- 10.7. instantiate n := n in H7, from 10.3
      have s10_7 : b n ≤ c n := by exact (hH7 n hK2 s10_3)
      -- 10.8. mun:abs-difference-lt x := a(n), c := L, δ := ε, from 10.4
      have s10_8 : L - ε < a n := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := a n) (c := L) (δ := ε))).mp s10_4).1
      -- 10.9. mun:abs-difference-lt x := c(n), c := L, δ := ε, from 10.5
      have s10_9 : c n < L + ε := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := c n) (c := L) (δ := ε))).mp s10_5).2
      -- 10.10. transitivity, from 10.8, 10.6
      have s10_10 : L - ε < b n := by exact lt_of_lt_of_le s10_8 s10_6
      -- 10.11. transitivity, from 10.7, 10.9
      have s10_11 : b n < L + ε := by exact lt_of_le_of_lt s10_7 s10_9
      -- 10.12. join 10.10, 10.11
      have s10_12 : L - ε < b n ∧ b n < L + ε := ⟨s10_10, s10_11⟩
      -- 10.13. mun:abs-difference-lt x := b(n), c := L, δ := ε, from 10.12
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := b n) (c := L) (δ := ε))).mpr ⟨s10_12.1, s10_12.2⟩
    -- 11. exhibit, from 10
    exact ⟨P + Q + K, add_pos (add_pos (s5a) (s6a)) (hH5), s10⟩
  -- the suffices line. D1 x := b, from G
  exact hG

end Parley.Stdlib.Sequences.LimitSqueeze
