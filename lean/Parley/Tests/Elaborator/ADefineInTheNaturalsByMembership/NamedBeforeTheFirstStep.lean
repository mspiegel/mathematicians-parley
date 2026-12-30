module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-define-in-the-naturals-by-membership.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineInTheNaturalsByMembership.NamedBeforeTheFirstStep

theorem named_before_the_first_step (j : ℤ) (hH1 : 0 < j) :
    (∃ n : ℤ, 0 < n ∧ n = 4 * j + 2) := by
  have hD1_kind : 0 < 2 * j + 1 := add_pos (mul_pos (by norm_num) (hH1)) (by norm_num)
  set! k : ℤ := 2 * j + 1 with hD1
  have hD1_pos := hD1_kind
  have hD2_kind : 0 < 2 * k := mul_pos (by norm_num) (hD1_pos)
  set! m : ℤ := 2 * k with hD2
  have hD2_pos := hD2_kind
  -- 1. algebra, from D1, D2
  have s1 : m = 4 * j + 2 := by
    simp only [hD1, hD2] at ⊢
    ring1
  -- 2. exhibit, from 1
  exact ⟨m, hD2_pos, s1⟩

end Parley.Tests.Elaborator.ADefineInTheNaturalsByMembership.NamedBeforeTheFirstStep
