module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-set-over-the-letter-of-the-item.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASetOverTheLetterOfTheItem.ASetOverTheLetterOfTheItem

theorem a_set_over_the_letter_of_the_item {P : Type*} [Group P] (N : Set P) (hH2 : N ⊆ (Set.univ : Set P)) :
    {t ∈ (Set.univ : Set P) | ∀ h ∈ N, t * h ∈ N ∧ t⁻¹ * h ∈ N} ⊆ (Set.univ : Set P) := by
  -- 1. mun:set-builder-subset
  exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun t : P => ∀ h ∈ N, t * h ∈ N ∧ t⁻¹ * h ∈ N)) (X := (Set.univ : Set P)))

end Parley.Tests.Elaborator.ASetOverTheLetterOfTheItem.ASetOverTheLetterOfTheItem
