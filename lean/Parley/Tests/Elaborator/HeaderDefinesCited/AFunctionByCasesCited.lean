module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Tests.Elaborator.HeaderDefinesCited.AFunctionByCases

/-! Written from tests/elaborator/header-defines-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.HeaderDefinesCited.AFunctionByCasesCited

theorem a_function_by_cases_cited (Y : Set ℤ) (hH1 : Y ⊆ (Set.univ : Set ℤ)) (g : ℤ → ℤ) (hD1 : ∀ y : ℤ, y ∈ Y → g y = @ite _ (y < 0) (Classical.propDecidable (y < 0)) (0 - y) y) :
    (∀ y ∈ Y, y < 0 → g y = 0 - y) := by
  -- 1. thm:a-function-by-cases, from D1, H1
  exact (Parley.Tests.Elaborator.HeaderDefinesCited.AFunctionByCases.a_function_by_cases (X := Y) hH1 (g := g) hD1)

end Parley.Tests.Elaborator.HeaderDefinesCited.AFunctionByCasesCited
