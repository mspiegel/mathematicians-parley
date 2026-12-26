module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/equations-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.EquationsTurned.ADenialAForAllSaysTurned

theorem a_denial_a_for_all_says_turned (u : ℝ) (hH2 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0) :
    (1 + u ^ 2) / (1 + u ^ 2) = 1 := by
  -- 1. algebra
  have r10_1 : 0 ≠ 1 + u ^ 2 := by exact Ne.symm (hH2 u)
  have hz1 : 1 + u ^ 2 ≠ 0 := r10_1.symm; field

end Parley.Tests.Elaborator.EquationsTurned.ADenialAForAllSaysTurned
