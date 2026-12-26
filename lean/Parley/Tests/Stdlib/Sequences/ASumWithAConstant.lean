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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Stdlib.Sequences.LimitConstant
public import Parley.Stdlib.Sequences.LimitSum

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.ASumWithAConstant

theorem a_sum_with_a_constant (u : ℤ → ℝ) (P : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u n - P) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u n + 7 - (P + 7)) < ε))) := by
  -- 1. thm:limit-constant c := 7
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (7 - 7) < ε)) := by exact (Parley.Stdlib.Sequences.LimitConstant.limit_constant (c := (7 : ℝ)))
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. thm:limit-sum a := u, b := (m ∈ ℕ ↦ 7), L := P, M := 7, from H3, 1
  exact (Parley.Stdlib.Sequences.LimitSum.limit_sum (a := u) (b := (fun m : ℤ => 7)) (L := P) (M := (7 : ℝ)) hH3 s1)

end Parley.Tests.Stdlib.Sequences.ASumWithAConstant
