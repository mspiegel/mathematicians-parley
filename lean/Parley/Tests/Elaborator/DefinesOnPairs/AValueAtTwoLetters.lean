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
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/defines-on-pairs.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.DefinesOnPairs.AValueAtTwoLetters

theorem a_value_at_two_letters (q : ℤ) (p : ℤ) (X : Set ℤ) (hH3 : X ⊆ (Set.univ : Set ℤ)) (Y : Set ℤ) (hH4 : Y ⊆ (Set.univ : Set ℤ)) (v : ℤ × ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ X → (∀ y : ℤ, y ∈ Y → v (x, y) = q * x - p * y)) (a : ℤ) (hH5 : a ∈ X) (b : ℤ) (hH6 : b ∈ Y) :
    True := by
  -- 1. mun:in-subset, from H3, H5
  -- 2. mun:in-subset, from H4, H6
  -- 3. membership, from D1, H5, H6, 1, 2
  exact trivial

end Parley.Tests.Elaborator.DefinesOnPairs.AValueAtTwoLetters
