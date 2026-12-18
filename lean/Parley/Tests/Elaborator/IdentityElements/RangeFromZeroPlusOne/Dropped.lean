module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/identity-elements/range-from-zero-plus-one.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.RangeFromZeroPlusOne.Dropped

theorem dropped (n : ℤ) (hH1 : 0 < n) (x : ℤ) (hH3 : x ∈ Finset.Icc (0 + 1 : ℤ) n) :
    0 < x + 1 := by
  -- 1. membership, from H3
  exact add_pos (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp (show x ∈ Finset.Icc (1 : ℤ) n by simpa only [zero_add] using hH3)).1) (by norm_num)

end Parley.Tests.Elaborator.IdentityElements.RangeFromZeroPlusOne.Dropped
