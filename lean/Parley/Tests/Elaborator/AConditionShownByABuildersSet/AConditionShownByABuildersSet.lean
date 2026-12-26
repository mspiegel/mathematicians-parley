module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-condition-shown-by-a-builders-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AConditionShownByABuildersSet.AConditionShownByABuildersSet

theorem a_condition_shown_by_a_builders_set (n : ℤ) (hH1 : 0 < n) (hH2 : (∑ᶠ p ∈ {k ∈ (Set.Icc (0 : ℤ) n : Set ℤ) | k > 0}, (1 / (p : ℚ) : ℚ)) = 2) :
    (∑ᶠ p ∈ {k ∈ (Set.Icc (0 : ℤ) n : Set ℤ) | k > 0}, (1 / (p : ℚ) : ℚ)) = 2 := by
  -- 1. restate D1, H2
  exact hH2

end Parley.Tests.Elaborator.AConditionShownByABuildersSet.AConditionShownByABuildersSet
