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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-function-put-inside-its-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.AFunctionPutInACalculation

theorem a_function_put_in_a_calculation (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (x : ℝ) (hH2 : x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (hH3 : LeanBridges.Functions.SameFunction f (fun t : ℝ => t + 1) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ))) (hH4 : x = 4) :
    f x = 5 := by
  -- 1. calculation
  calc f x = x + 1 := by simp only [(hH3).value (hH2)]
    _ = 4 + 1 := congrArg (fun t : ℝ => t + 1) hH4
    _ = 5 := by norm_num

end Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.AFunctionPutInACalculation
