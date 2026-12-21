module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/a-substitute-row-read-at-its-reasons-equation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASubstituteRowReadAtItsReasonsEquation.ARowPuttingAValueByAHypothesis

theorem a_row_putting_a_value_by_a_hypothesis (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (x : ℝ) (hH4 : x ∈ D) (L : ℝ) (hH6 : f x = g x) (hH7 : abs (f x - L) < 1) :
    abs (g x - L) < 1 := by
  -- 1. substitute
  have c1 : f x = g x := congrArg (fun t : ℝ => t) hH6
  have row1 : abs (g x - L) < 1 := Eq.subst (motive := (fun t : ℝ => abs (t - L) < 1)) c1 hH7
  exact row1

end Parley.Tests.Elaborator.ASubstituteRowReadAtItsReasonsEquation.ARowPuttingAValueByAHypothesis
