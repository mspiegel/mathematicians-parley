module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from tests/notations/divisibility.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Divisibility.OneIsNotEven

theorem one_is_not_even :
    ¬ (∃ k : ℤ, 1 = 2 * k) := by
  -- 1. arithmetic
  have s1 : Odd (1 : ℤ) := by norm_num
  -- 2. mun:odd-not-even n := 1, from 1
  exact (Parley.Items.Stdlib.Divisibility.mun_odd_not_even (n := (1 : ℤ)) s1)

end Parley.Tests.Notations.Divisibility.OneIsNotEven
