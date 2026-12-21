module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from tests/stdlib/divisibility.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Divisibility.AnEvenNumberIsDivisibleByTwo

theorem an_even_number_is_divisible_by_two (n : ℤ) (hH2 : (2 : ℤ) ∣ n) :
    (2 : ℤ) ∣ n := by
  -- 1. def:even, from H2
  exact hH2

end Parley.Tests.Stdlib.Divisibility.AnEvenNumberIsDivisibleByTwo
