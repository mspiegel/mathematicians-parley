module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-range-end-a-defined-name.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARangeEndADefinedName.ValuesOfAFunctionToAnOddEnd

lemma values_of_a_function_to_an_odd_end (m : ℤ) (hH1 : 0 ≤ m) (t : ℤ → ℂ) :
    True := by
  -- 1. membership, from H2
  exact trivial

end Parley.Tests.Elaborator.ARangeEndADefinedName.ValuesOfAFunctionToAnOddEnd
