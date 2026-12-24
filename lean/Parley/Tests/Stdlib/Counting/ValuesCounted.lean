module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Stdlib.Counting.SizeOfImage

/-! Written from tests/stdlib/counting.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Counting.ValuesCounted

theorem values_counted {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (B : Set β) (g : α → β) (hH3 : Set.MapsTo g A B) (hH4 : A.Finite) :
    ((g '' (A ∩ A)).ncard : ℤ) ≤ (A.ncard : ℤ) := by
  -- 1. thm:size-of-image, from H3, H4
  exact (Parley.Stdlib.Counting.SizeOfImage.size_of_image (X := A) (W := B) (f := g) hH3 hH4).2

end Parley.Tests.Stdlib.Counting.ValuesCounted
