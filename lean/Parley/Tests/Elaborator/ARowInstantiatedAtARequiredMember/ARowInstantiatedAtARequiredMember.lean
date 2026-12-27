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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-row-instantiated-at-a-required-member.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARowInstantiatedAtARequiredMember.ARowInstantiatedAtARequiredMember

theorem a_row_instantiated_at_a_required_member (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (g : ℤ → ℤ) (hH2 : Set.MapsTo g X (Set.univ : Set ℤ)) (hH3 : ∀ x ∈ X, g x ∈ X) (hH4 : ∀ x ∈ X, x + g x = 7) (y : ℤ) (hH5 : y ∈ X) :
    g (g y) + g y = 7 := by
  -- 1. instantiate x := y in H3, from H5
  have s1 : g y ∈ X := by exact (hH3 y hH5)
  -- 2. instantiate x := g(y) in H3
  have s2 : g (g y) ∈ X := by exact (hH3 (g y) (hH3 y hH5))
  -- 3. mun:in-subset, from H1, 2
  -- 4. mun:in-subset, from H1, 1
  -- 5. calculation
  have r25_1 : g y ∈ X := by exact s1
  calc g (g y) + g y = g y + g (g y) := by ring1
    _ = 7 := by exact (hH4 (g y) r25_1)

end Parley.Tests.Elaborator.ARowInstantiatedAtARequiredMember.ARowInstantiatedAtARequiredMember
