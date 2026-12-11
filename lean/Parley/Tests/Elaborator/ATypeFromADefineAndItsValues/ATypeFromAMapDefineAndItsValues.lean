module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/a-type-from-a-define-and-its-values.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ATypeFromADefineAndItsValues.ATypeFromAMapDefineAndItsValues

theorem a_type_from_a_map_define_and_its_values (F : ℂ → ℂ) (hH2 : ∀ a : ℝ, ∃ m : ℝ, (m : ℂ) = (fun x : ℝ => F (x : ℂ)) a) :
    True := by
  set g : ℝ → ℂ := (fun x : ℝ => F (x : ℂ)) with hD1
  -- 1. mun:function-on-domain Y := ℝ, from D1, H2
  exact trivial

end Parley.Tests.Elaborator.ATypeFromADefineAndItsValues.ATypeFromAMapDefineAndItsValues
