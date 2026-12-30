module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Tests.Elaborator.ARangeEndADefinedName.ValuesOfAFunctionToAnOddEnd

/-! Written from tests/elaborator/a-range-end-a-defined-name.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARangeEndADefinedName.ARangeEndADefinedName

theorem a_range_end_a_defined_name (m : ℤ) (hH1 : 0 ≤ m) (c : ℂ) :
    True := by
  have hD1_kind : 0 < 2 * m + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * m) (mul_nonneg (by norm_num) (hH1)))
  set! N : ℤ := 2 * m + 1 with hD1
  have hD1_pos := hD1_kind
  set! f : ℤ → ℂ := fun k : ℤ => c ^ k.toNat with hD2
  -- 1. membership, from D2
  -- 2. mun:function-into, from 1
  -- 3. lem:values-of-a-function-to-an-odd-end t := f, from D1, 2
  -- 4. proof
  -- what this block shows, Lean's types give
  exact trivial

end Parley.Tests.Elaborator.ARangeEndADefinedName.ARangeEndADefinedName
