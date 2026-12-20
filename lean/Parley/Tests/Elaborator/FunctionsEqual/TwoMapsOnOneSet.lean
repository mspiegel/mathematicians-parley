module

public import Functions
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/functions-equal.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.FunctionsEqual.TwoMapsOnOneSet

theorem two_maps_on_one_set {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (B : Set β) (f : α → β) (hH3 : Set.MapsTo f A B) (g : α → β) (hH4 : Set.MapsTo g A B) (hH5 : LeanBridges.Functions.SameFunction f g A A) :
    LeanBridges.Functions.SameFunction g f A A := by
  -- 1. restate H5
  exact hH5.symm

end Parley.Tests.Elaborator.FunctionsEqual.TwoMapsOnOneSet
