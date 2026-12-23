module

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

/-! Written from proofs/setmm/limit-negative.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.LimitNegative.LimitNegative

theorem limit_negative (x : ℤ → ℝ) (L : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((fun n : ℤ => -x n) a - -L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (-x n - -L) < ε)) := by
    intro ε
    intro hA1
    -- 1. def:sequence-limit, from H3
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε)) := hH3
    -- 2. instantiate ε := ε in line 1, from A1
    have s2 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - L) < ε) := by exact (s1 ε hA1)
    -- 3. obtain N from line 2
    obtain ⟨N, s3a, s3b⟩ := s2
    -- 4. proof
    have s4 : ∀ n : ℤ, 0 < n → n ≥ N → abs (-x n - -L) < ε := by
      intro n hK2
      intro hA2
      -- 4.1. instantiate n := n in line 3, from A2
      have s4_1 : abs (x n - L) < ε := by exact (s3b n hK2 hA2)
      -- 4.2. membership, from H1
      -- 4.3. algebra
      have s4_3 : -x n - -L = -(x n - L) := by ring1
      -- 4.4. calculation
      have s4_4 : abs (-x n - -L) = abs (x n - L) := by
        calc abs (-x n - -L) = abs (-(x n - L)) := congrArg (fun t : ℝ => abs t) s4_3
          _ = abs (x n - L) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := x n - L))
      -- 4.5. substitute |−x(n) − −L| = |x(n) − L| (line 4.4) into line 4.1
      exact Eq.subst (motive := (fun t : ℝ => t < ε)) s4_4.symm s4_1
    -- 5. exhibit, from 4
    exact ⟨N, s3a, s4⟩
  -- the suffices line. def:sequence-limit x := (n ∈ ℕ ↦ −x(n)), L := −L, from G
  exact hG

end Parley.Proofs.Setmm.LimitNegative.LimitNegative
