module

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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from tests/notations/divisibility.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Divisibility.ZeroIsEven

theorem zero_is_even :
    (∃ k : ℤ, 0 = 2 * k) := by
  -- 1. arithmetic
  have s1 : (0 : ℤ) = 2 * 0 := by norm_num
  -- 2. def:even n := 0, from 1
  exact ⟨(0 : ℤ), by norm_num⟩

end Parley.Tests.Notations.Divisibility.ZeroIsEven
