module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Limits.PuncturedIntervalInBoth

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.APuncturedIntervalInTwoSets

theorem a_punctured_interval_in_two_sets (S : Set ℝ) (hH1 : S ⊆ (Set.univ : Set ℝ)) (T : Set ℝ) (hH2 : T ⊆ (Set.univ : Set ℝ)) (c : ℝ) (hH4 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) \ ({c} : Set ℝ) ⊆ S) (hH5 : (Set.Ioo (c - 2) (c + 2) : Set ℝ) \ ({c} : Set ℝ) ⊆ T) :
    (Set.Ioo (c - min 1 2) (c + min 1 2) : Set ℝ) \ ({c} : Set ℝ) ⊆ S ∩ T := by
  -- 1. mun:punctured-interval-in-both D := S, E := T, a := c, p := 1, q := 2, from H1, H2, H4, H5
  exact (Parley.Stdlib.Limits.PuncturedIntervalInBoth.punctured_interval_in_both (D := S) hH1 (E := T) hH2 (a := c) (p := (1 : ℝ)) (q := (2 : ℝ)) hH4 hH5)

end Parley.Tests.Stdlib.Limits.APuncturedIntervalInTwoSets
