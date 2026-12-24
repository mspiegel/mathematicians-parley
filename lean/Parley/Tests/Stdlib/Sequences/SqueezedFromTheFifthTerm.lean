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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Stdlib.Sequences.LimitConstant
public import Parley.Stdlib.Sequences.LimitSqueeze

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.SqueezedFromTheFifthTerm

theorem squeezed_from_the_fifth_term (u : ℤ → ℝ) (v : ℤ → ℝ) (hH3 : ∀ m : ℤ, 0 < m → m ≥ 5 → 0 ≤ u m) (hH4 : ∀ m : ℤ, 0 < m → m ≥ 5 → u m ≤ v m) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (v n - 0) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u n - 0) < ε))) := by
  -- 1. thm:limit-constant c := 0
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (0 - 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitConstant.limit_constant (c := (0 : ℝ)))
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. thm:limit-squeeze a := (m ∈ ℕ ↦ 0), b := u, c := v, L := 0, K := 5, from H3, H4, H5, 1
  exact (Parley.Stdlib.Sequences.LimitSqueeze.limit_squeeze (a := (fun m : ℤ => 0)) (b := u) (c := v) (L := (0 : ℝ)) (K := (5 : ℤ)) (by norm_num) hH3 hH4 s1 hH5)

end Parley.Tests.Stdlib.Sequences.SqueezedFromTheFifthTerm
