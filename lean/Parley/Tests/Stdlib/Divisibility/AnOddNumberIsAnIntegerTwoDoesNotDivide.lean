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

namespace Parley.Tests.Stdlib.Divisibility.AnOddNumberIsAnIntegerTwoDoesNotDivide

theorem an_odd_number_is_an_integer_two_does_not_divide (n : ℤ) (hH2 : True ∧ ¬ (2 : ℤ) ∣ n) :
    (True ∧ ¬ (2 : ℤ) ∣ n) := by
  -- 1. def:odd, from H2
  exact ⟨by trivial, hH2.2⟩

end Parley.Tests.Stdlib.Divisibility.AnOddNumberIsAnIntegerTwoDoesNotDivide
