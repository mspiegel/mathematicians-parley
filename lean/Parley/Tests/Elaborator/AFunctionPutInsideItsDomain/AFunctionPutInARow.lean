module

public import Functions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-function-put-inside-its-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.AFunctionPutInARow

theorem a_function_put_in_a_row (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (x : ℝ) (hH2 : x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (hH3 : LeanBridges.Functions.SameFunction f (fun t : ℝ => t + 1) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ))) (hH4 : f x < 5) :
    x + 1 < 5 := by
  -- 1. substitute
  have c1 : f x = x + 1 := by simp only [(hH3).value (hH2)]
  have row1 : x + 1 < 5 := Eq.subst (motive := (fun t : ℝ => t < 5)) c1 hH4
  exact row1

end Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.AFunctionPutInARow
