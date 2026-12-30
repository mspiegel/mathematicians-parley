module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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

/-! Written from tests/notations/there-is-wordings.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.ThereIsWordings.NoFunction

theorem no_function (A : Set ℤ) (hH1 : A ⊆ (Set.univ : Set ℤ)) (hH2 : ¬ (∃ f : ℤ → ℤ, Set.MapsTo f A (Set.univ : Set ℤ) ∧ (∃ x ∈ A, f x = 0))) :
    ¬ (∃ f : ℤ → ℤ, Set.MapsTo f A (Set.univ : Set ℤ) ∧ (∃ x ∈ A, f x = 0)) := by
  -- 1. restate H2
  exact hH2

end Parley.Tests.Notations.ThereIsWordings.NoFunction
