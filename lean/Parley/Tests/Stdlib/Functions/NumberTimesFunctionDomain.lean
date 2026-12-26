module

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

/-! Written from tests/stdlib/functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Functions.NumberTimesFunctionDomain

theorem number_times_function_domain {α : Type*} [Nonempty α] (A : Set α) (f : α → ℝ) (hH2 : Set.MapsTo f A (Set.univ : Set ℝ)) (c : ℝ) :
    A = A := by
  -- 1. mun:functions-number-times-function-domain
  exact (Parley.Items.Stdlib.Functions.mun_number_times_function_domain (X := A) (f := f) (c := c))

end Parley.Tests.Stdlib.Functions.NumberTimesFunctionDomain
