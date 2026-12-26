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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-function-put-inside-its-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.AFunctionPutUnderABinder

theorem a_function_put_under_a_binder (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (hH2 : LeanBridges.Functions.SameFunction f (fun t : ℝ => t + 1) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ))) (hH3 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), f x < 5) :
    (∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), x + 1 < 5) := by
  -- 1. substitute f = the map sending t ∈ ℝ ∖ {0} to t + 1 (H2) into H3
  refine Iff.mp ?_ hH3; agrees_at_members ((hH2).value)

end Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.AFunctionPutUnderABinder
