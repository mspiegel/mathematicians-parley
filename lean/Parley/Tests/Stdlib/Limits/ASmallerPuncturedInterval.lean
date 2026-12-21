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
public import Parley.Stdlib.Limits.PuncturedIntervalShrinks

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.ASmallerPuncturedInterval

theorem a_smaller_punctured_interval (S : Set ℝ) (hH1 : S ⊆ (Set.univ : Set ℝ)) (c : ℝ) (w : ℝ) (hH4 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) \ ({c} : Set ℝ) ⊆ S) :
    (Set.Ioo (c - min 1 w) (c + min 1 w) : Set ℝ) \ ({c} : Set ℝ) ⊆ S := by
  -- 1. mun:punctured-interval-shrinks D := S, a := c, p := 1, q := w, from H1, H4
  exact (Parley.Stdlib.Limits.PuncturedIntervalShrinks.punctured_interval_shrinks (D := S) hH1 (a := c) (p := (1 : ℝ)) (q := w) hH4)

end Parley.Tests.Stdlib.Limits.ASmallerPuncturedInterval
