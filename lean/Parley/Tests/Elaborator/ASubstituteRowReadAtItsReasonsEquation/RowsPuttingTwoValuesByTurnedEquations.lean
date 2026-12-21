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

namespace Parley.Tests.Elaborator.ASubstituteRowReadAtItsReasonsEquation.RowsPuttingTwoValuesByTurnedEquations

theorem rows_putting_two_values_by_turned_equations (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (x : ℝ) (hH4 : x ∈ D) (c : ℝ) (hH5 : c ∈ D) (ε : ℝ) (hH7 : g x = f x) (hH8 : g c = f c) (hH9 : abs (f x - f c) < ε) :
    abs (g x - g c) < ε := by
  -- 1. substitute
  have c1 : f x = g x := congrArg (fun t : ℝ => t) hH7.symm
  have row1 : abs (g x - f c) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - f c) < ε)) c1 hH9
  have c2 : f c = g c := congrArg (fun t : ℝ => t) hH8.symm
  have row2 : abs (g x - g c) < ε := Eq.subst (motive := (fun t : ℝ => abs (g x - t) < ε)) c2 row1
  exact row2

end Parley.Tests.Elaborator.ASubstituteRowReadAtItsReasonsEquation.RowsPuttingTwoValuesByTurnedEquations
