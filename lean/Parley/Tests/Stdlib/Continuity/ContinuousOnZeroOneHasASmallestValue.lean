module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Continuity.ExtremeValueMinimum

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.ContinuousOnZeroOneHasASmallestValue

theorem continuous_on_zero_one_has_a_smallest_value (u : ℝ → ℝ) (hH1 : Set.MapsTo u (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ)) (hH2 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ∧ (∀ c ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), abs (x - c) < δ → abs (u x - u c) < ε)))) :
    (∃ t ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), ∀ y ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), u t ≤ u y) := by
  -- 1. thm:extreme-value-minimum a := 0, b := 1, f := u, from H2
  exact (Parley.Stdlib.Continuity.ExtremeValueMinimum.extreme_value_minimum (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) (f := u) (Set.mapsTo_univ _ _) hH2)

end Parley.Tests.Stdlib.Continuity.ContinuousOnZeroOneHasASmallestValue
