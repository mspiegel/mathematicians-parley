module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Parley.Proofs.Setmm.LimitUnique.LimitAtMost

/-! Written from proofs/setmm/limit-unique.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.LimitUnique.LimitUnique

theorem limit_unique (x : ℤ → ℝ) (A : ℝ) (B : ℝ) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - A) < ε))) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x n - B) < ε))) :
    A = B := by
  -- 1. lem:limit-at-most, from H4, H5
  have s1 : A ≤ B := by exact (Parley.Proofs.Setmm.LimitUnique.LimitAtMost.limit_at_most (x := x) (A := A) (B := B) hH4 hH5)
  -- 2. lem:limit-at-most A := B, B := A, from H4, H5
  have s2 : B ≤ A := by exact (Parley.Proofs.Setmm.LimitUnique.LimitAtMost.limit_at_most (x := x) (A := B) (B := A) hH5 hH4)
  -- 3. antisymmetry, from 1, 2
  exact le_antisymm s1 s2

end Parley.Proofs.Setmm.LimitUnique.LimitUnique
