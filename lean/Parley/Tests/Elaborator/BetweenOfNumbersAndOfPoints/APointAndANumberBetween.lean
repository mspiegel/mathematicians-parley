module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/between-of-numbers-and-of-points.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.BetweenOfNumbersAndOfPoints.APointAndANumberBetween

theorem a_point_and_a_number_between (A : ℂ) (B : ℂ) (P : ℂ) (c : ℝ) (x : ℝ) (hH6 : Sbtw ℝ A P B) (hH7 : ∃ ξ : ℝ, (c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c) ∧ ξ > 0) :
    (Sbtw ℝ A P B ∧ (∃ ξ : ℝ, (c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c) ∧ ξ > 0)) := by
  -- 1. join H6, H7
  exact ⟨hH6, hH7⟩

end Parley.Tests.Elaborator.BetweenOfNumbersAndOfPoints.APointAndANumberBetween
