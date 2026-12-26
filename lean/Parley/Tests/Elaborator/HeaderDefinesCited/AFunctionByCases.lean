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

/-! Written from tests/elaborator/header-defines-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.HeaderDefinesCited.AFunctionByCases

theorem a_function_by_cases (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (g : ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ X → g x = @ite _ (x < 0) (Classical.propDecidable (x < 0)) (0 - x) x) :
    (∀ x ∈ X, x < 0 → g x = 0 - x) := by
  -- 1. proof
  intro x hK1
  intro hA1
  -- 1.1. D1, from A1, K1
  simp (disch := omega) only [hD1 _ hK1, ↓ite_eq_left hA1]

end Parley.Tests.Elaborator.HeaderDefinesCited.AFunctionByCases
