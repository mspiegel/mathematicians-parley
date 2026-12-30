module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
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

/-! Written from tests/elaborator/an-exhibit-of-a-there-is.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnExhibitOfAThereIs.AFunctionShown

theorem a_function_shown (A : Set ℤ) (hH1 : A ⊆ (Set.univ : Set ℤ)) (u : ℤ → ℤ) (hH2 : Set.MapsTo u A (Set.univ : Set ℤ)) (hH3 : ∃ g ∈ A, u g = 5) :
    (∃ f : ℤ → ℤ, Set.MapsTo f A (Set.univ : Set ℤ) ∧ (∃ g ∈ A, f g = 5)) := by
  -- 1. exhibit, from H2, H3
  exact ⟨u, Set.mapsTo_univ _ _, hH3⟩

end Parley.Tests.Elaborator.AnExhibitOfAThereIs.AFunctionShown
