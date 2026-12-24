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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Sequences.LimitOfEqualTerms

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.EqualFromTheFourthTerm

theorem equal_from_the_fourth_term (u : ℤ → ℝ) (v : ℤ → ℝ) (hH3 : ∀ m : ℤ, 0 < m → m ≥ 4 → u m = v m) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u n - 9) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (v n - 9) < ε))) := by
  -- 1. thm:limit-of-equal-terms a := u, b := v, L := 9, K := 4, from H3, H4
  exact (Parley.Stdlib.Sequences.LimitOfEqualTerms.limit_of_equal_terms (a := u) (b := v) (L := (9 : ℝ)) (K := (4 : ℤ)) (by norm_num) hH3 hH4)

end Parley.Tests.Stdlib.Sequences.EqualFromTheFourthTerm
