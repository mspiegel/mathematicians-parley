module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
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
public import Parley.Items.Stdlib.Calculus

/-! Written from tests/elaborator/an-interval-between-bound-letters.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnIntervalBetweenBoundLetters.EndBoundOverAnInterval

theorem end_bound_over_an_interval (b : ℝ) :
    (∀ u ∈ (Set.Icc (0 : ℝ) b : Set ℝ), ∀ w ∈ (Set.Icc u b : Set ℝ), 0 ≤ w) := by
  -- 1. proof
  intro u hK1
  intro w hK2
  -- 1.1. def:interval a := 0, x := u, from K1
  have s1_1 : 0 ≤ u := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := (0 : ℝ)) (b := b))).mp hK1).1.2
  -- 1.2. def:interval a := u, x := w, from K2
  have s1_2 : u ≤ w := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := w) (a := u) (b := b))).mp hK2).1.2
  -- 1.3. transitivity, from 1.1, 1.2
  exact le_trans s1_1 s1_2

end Parley.Tests.Elaborator.AnIntervalBetweenBoundLetters.EndBoundOverAnInterval
