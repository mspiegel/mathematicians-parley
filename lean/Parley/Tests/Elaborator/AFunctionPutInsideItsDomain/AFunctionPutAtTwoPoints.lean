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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-function-put-inside-its-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.AFunctionPutAtTwoPoints

theorem a_function_put_at_two_points (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (x : ℝ) (hH2 : x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (y : ℝ) (hH3 : y ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (hH4 : LeanBridges.Functions.SameFunction f (fun t : ℝ => t + 1) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ))) :
    f x * f y = (x + 1) * (y + 1) := by
  -- 1. substitute H4
  simp only [(hH4).value (hH2), (hH4).value (hH3)]

end Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.AFunctionPutAtTwoPoints
