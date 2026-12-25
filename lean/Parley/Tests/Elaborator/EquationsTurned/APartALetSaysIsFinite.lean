module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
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
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting

/-! Written from tests/elaborator/equations-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.EquationsTurned.APartALetSaysIsFinite

theorem a_part_a_let_says_is_finite {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (Z : Set β) (hH2 : A.Finite) (Y : Set α) (hH3 : Y ⊆ A) (hH5 : ∃ g : α → β, Set.BijOn g Y Z) :
    Z.encard = ((Y.ncard : ℕ) : ℕ∞) := by
  -- 1. mun:card-equal, from H5
  have r88_1 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := A) (Y := Y) hH2 hH3)
  exact (Parley.Items.Stdlib.Counting.mun_card_equal (X := Y) (Y := Z) r88_1 hH5).symm

end Parley.Tests.Elaborator.EquationsTurned.APartALetSaysIsFinite
