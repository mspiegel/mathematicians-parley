module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/arguments-equal-by-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.ValuesAtArgumentsEqualByAlgebra

theorem values_at_arguments_equal_by_algebra (n : ℤ) (hH1 : 0 < n) (f : ℤ → ℝ) :
    f (n + 1 - 1) + f n = 2 * f n := by
  -- 1. algebra
  rw [show f (n + 1 - 1) = f n by ring_nf]; ring1

end Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.ValuesAtArgumentsEqualByAlgebra
