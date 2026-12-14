module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/arguments-equal-by-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.ValuesAtHalvesAdded

theorem values_at_halves_added (x : ℝ) (g : ℝ → ℝ) (hH3 : g x = 3) :
    g (x / 2 + x / 2) = 3 := by
  -- 1. algebra, from H3
  linear_combination (norm := (rw [show g (x / 2 + x / 2) = g x by ring_nf]; ring1)) hH3

end Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.ValuesAtHalvesAdded
