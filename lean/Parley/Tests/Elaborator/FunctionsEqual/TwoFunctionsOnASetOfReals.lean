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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/functions-equal.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.FunctionsEqual.TwoFunctionsOnASetOfReals

theorem two_functions_on_a_set_of_reals (I : Set ℝ) (hH1 : I ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f I (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g I (Set.univ : Set ℝ)) (hH4 : LeanBridges.Functions.SameFunction f g I I) :
    LeanBridges.Functions.SameFunction g f I I := by
  -- 1. restate H4
  exact hH4.symm

end Parley.Tests.Elaborator.FunctionsEqual.TwoFunctionsOnASetOfReals
