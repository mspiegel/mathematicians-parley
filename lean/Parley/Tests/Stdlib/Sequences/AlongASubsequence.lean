module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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
public import Parley.Stdlib.Sequences.LimitSubsequence

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.AlongASubsequence

theorem along_a_subsequence (u : ℤ → ℝ) (P : ℝ) (t : ℤ → ℤ) (hH3 : Set.MapsTo t {n : ℤ | 0 < n} {n : ℤ | 0 < n}) (hH4 : ∀ k : ℤ, 0 < k → k ≤ t k) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u n - P) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u (t n) - P) < ε))) := by
  -- 1. thm:limit-subsequence x := u, s := t, L := P, from H4, H5
  exact (Parley.Stdlib.Sequences.LimitSubsequence.limit_subsequence (x := u) (s := t) hH3 (L := P) hH4 hH5)

end Parley.Tests.Stdlib.Sequences.AlongASubsequence
