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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/a-function-put-inside-its-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.APointASubstituteRowRequires

theorem a_point_a_substitute_row_requires {α β : Type*} [Nonempty α] [Nonempty β] (X : Set β) (Y : Set α) (p : α → β) (hH3 : Set.MapsTo p Y X) (f : β → ℝ) (hH4 : Set.MapsTo f X (Set.univ : Set ℝ)) (g : β → ℝ) (hH5 : Set.MapsTo g X (Set.univ : Set ℝ)) (hH6 : LeanBridges.Functions.SameFunction f g X X) (y : α) (hH7 : y ∈ Y) (hH8 : f (p y) = 2) :
    g (p y) = 2 := by
  -- 1. mun:function-value f := p, x := y, from H7
  have s1 : p y ∈ X := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := Y) (E := X) (f := p) (x := y) hH7 hH3)
  -- 2. substitute
  have r107_1 : p y ∈ X := by exact s1
  have c1 : LeanBridges.Functions.SameFunction f g X X := by exact hH6
  have row1 : g (p y) = 2 := by simpa only [(c1).value (r107_1)] using hH8
  exact row1

end Parley.Tests.Elaborator.AFunctionPutInsideItsDomain.APointASubstituteRowRequires
