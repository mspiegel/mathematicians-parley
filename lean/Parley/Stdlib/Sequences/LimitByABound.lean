module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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

namespace Parley.Stdlib.Sequences.LimitByABound

theorem limit_by_a_bound (a : ℤ → ℝ) (e : ℤ → ℝ) (L : ℝ) (hH4 : ∀ n : ℤ, 0 < n → abs (a n - L) ≤ e n) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (e n - 0) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε)) := by
    intro ε
    intro hA1
    -- 1. D1 x := e, from H5
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (e n - 0) < ε)) := hH5
    -- 2. instantiate ε := ε in line 1, from A1
    have s2 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (e n - 0) < ε) := by exact (s1 ε hA1)
    -- 3. obtain P from line 2
    obtain ⟨P, s3a, s3b⟩ := s2
    -- 4. proof
    have s4 : ∀ n : ℤ, 0 < n → n ≥ P → abs (a n - L) < ε := by
      intro n hK2
      intro hA2
      -- 4.1. instantiate n := n in H4
      have s4_1 : abs (a n - L) ≤ e n := by exact (hH4 n hK2)
      -- 4.2. instantiate n := n in line 3, from A2
      have s4_2 : abs (e n - 0) < ε := by exact (s3b n hK2 hA2)
      -- 4.3. mun:abs-difference-lt x := e(n), c := 0, δ := ε, from 4.2
      have s4_3 : e n < 0 + ε := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := e n) (c := (0 : ℝ)) (δ := ε))).mp s4_2).2
      -- 4.4. calculation
      calc abs (a n - L) ≤ e n := s4_1
        _ < 0 + ε := s4_3
        _ = ε := by
            refine (show 0 + ε = ε ↔ ε = ε by simp only [zero_add]).mpr ?_
            ring1
    -- 5. exhibit, from 4
    exact ⟨P, s3a, s4⟩
  -- the suffices line. D1 x := a, from G
  exact hG

end Parley.Stdlib.Sequences.LimitByABound
