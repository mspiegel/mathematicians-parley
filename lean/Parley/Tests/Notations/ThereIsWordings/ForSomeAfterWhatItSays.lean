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

/-! Written from tests/notations/there-is-wordings.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.ThereIsWordings.ForSomeAfterWhatItSays

theorem for_some_after_what_it_says (A : Set ℤ) (hH1 : A ⊆ (Set.univ : Set ℤ)) (j : ℤ → ℤ) (hH2 : Set.MapsTo j A (Set.univ : Set ℤ)) (u : ℤ) (hH4 : ∃ g ∈ A, j g = u) :
    (∃ f : ℤ → ℤ, Set.MapsTo f A (Set.univ : Set ℤ) ∧ (∃ g ∈ A, u = f g)) := by
  -- 1. obtain h from H4
  obtain ⟨h, s1a, s1b⟩ := hH4
  -- 2. restate 1
  have s2 : u = j h := by exact s1b.symm
  -- 3. exhibit, from H2, 1, 2
  exact ⟨j, Set.mapsTo_univ _ _, h, s1a, s1b.symm⟩

end Parley.Tests.Notations.ThereIsWordings.ForSomeAfterWhatItSays
