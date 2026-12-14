module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Numbers.SumWithConjugateReal

/-! Written from tests/stdlib/numbers.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Numbers.ASumWithTheConjugate

theorem a_sum_with_the_conjugate (z : ℂ) :
    (∃ m : ℝ, (m : ℂ) = z + (starRingEnd ℂ) z) := by
  -- 1. mun:sum-with-conjugate-real
  exact (Parley.Stdlib.Numbers.SumWithConjugateReal.sum_with_conjugate_real (z := z))

end Parley.Tests.Stdlib.Numbers.ASumWithTheConjugate
