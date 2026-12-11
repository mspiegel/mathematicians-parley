module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-one-to-one-value-carried.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AOneToOneValueCarried.AOneToOneValueCarried

theorem a_one_to_one_value_carried (N : ℤ) (hH1 : 0 < N) (a : ℤ → ℚ) (hH2 : Set.MapsTo a (Set.Icc (1 : ℤ) N : Set ℤ) (Set.univ : Set ℚ) ∧ Set.InjOn a (Set.Icc (1 : ℤ) N : Set ℤ)) (i : ℤ) (hH3 : i ∈ Finset.Icc (1 : ℤ) N) :
    True := by
  -- 1. membership, from H2, H3
  exact trivial

end Parley.Tests.Elaborator.AOneToOneValueCarried.AOneToOneValueCarried
