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
public import Parley.Stdlib.Sequences.LimitSqueeze

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.LimitOfEqualTerms

theorem limit_of_equal_terms (a : ℤ → ℝ) (b : ℤ → ℝ) (L : ℝ) (K : ℤ) (hH4 : 0 < K) (hH5 : ∀ n : ℤ, 0 < n → n ≥ K → a n = b n) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - L) < ε))) := by
  -- 1. proof
  have s1 : ∀ n : ℤ, 0 < n → n ≥ K → a n ≤ b n := by
    intro n hK1
    intro hA1
    -- 1.1. instantiate n := n in H5, from A1
    have s1_1 : a n = b n := by exact (hH5 n hK1 hA1)
    -- 1.2. inequalities
    linarith only [s1_1]
  -- 2. proof
  have s2 : ∀ n : ℤ, 0 < n → n ≥ K → b n ≤ a n := by
    intro n hK1
    intro hA1
    -- 2.1. instantiate n := n in H5, from A1
    have s2_1 : a n = b n := by exact (hH5 n hK1 hA1)
    -- 2.2. inequalities
    linarith only [s2_1]
  -- 3. thm:limit-squeeze c := a, from H6, 1, 2
  exact (Parley.Stdlib.Sequences.LimitSqueeze.limit_squeeze (a := a) (b := b) (c := a) (L := L) (K := K) hH4 s1 s2 hH6 hH6)

end Parley.Stdlib.Sequences.LimitOfEqualTerms
