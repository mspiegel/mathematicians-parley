module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-map-into-the-rationals-on-a-part.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapIntoTheRationalsOnAPart.OneTermOfARationalMap

theorem one_term_of_a_rational_map (B : ℤ → ℚ) :
    (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (B k : ℚ)) = B 0 := by
  -- 1. mun:sum-single a := 0
  exact (Parley.Items.Stdlib.Sums.mun_sum_single (t := B) (a := (0 : ℤ)))

end Parley.Tests.Elaborator.AMapIntoTheRationalsOnAPart.OneTermOfARationalMap
