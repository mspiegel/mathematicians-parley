module

public import Functions
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-condition-shown-by-a-builders-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AConditionShownByABuildersSet.AMapAskedOverItsSet

theorem a_map_asked_over_its_set (f : ℝ → ℝ) (hH1 : Set.MapsTo f ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) (Set.univ : Set ℝ)) (hH2 : LeanBridges.Functions.SameFunction f (fun x : ℝ => 1 / x) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ))) :
    LeanBridges.Functions.SameFunction f (fun x : ℝ => 1 / x) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) ((Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ)) := by
  have r30_1 : ∀ x ∈ (Set.univ : Set ℝ) \ ({(0 : ℝ)} : Set ℝ), x ≠ 0 := by
    intro x h_x
    have hI : x ≠ 0 := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.univ : Set ℝ)) (a := (0 : ℝ)) (u := x))).mp h_x).2)
    exact hI
  -- 1. restate H2
  exact hH2

end Parley.Tests.Elaborator.AConditionShownByABuildersSet.AMapAskedOverItsSet
