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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/stdlib/numbers.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Numbers.ARealNumberIsItsOwnConjugate

theorem a_real_number_is_its_own_conjugate (x : ℝ) :
    (starRingEnd ℂ) (x : ℂ) = (x : ℂ) := by
  -- 1. mun:conj-real
  exact (Parley.Items.Stdlib.Numbers.mun_conj_real (x := x))

end Parley.Tests.Stdlib.Numbers.ARealNumberIsItsOwnConjugate
