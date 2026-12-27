module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-product-over-each-part.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AProductOverEachPart.AProductOverEachPart

theorem a_product_over_each_part (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (hH2 : X.Finite) (a : ℤ) :
    (∀ Y ∈ 𝒫 X, True) := by
  -- 1. proof
  have s1 : ∀ x ∈ X, True := by
    intro x hK1
    -- 1.1. mun:in-subset, from H1, K1
    -- 1.2. membership, from 1.1
    exact trivial
  -- 2. mun:product-integer-terms, from H2, 1
  exact (Parley.Items.Stdlib.Sums.mun_product_integer_terms (t := (fun x : ℤ => a * x)) (X := X) hH2)

end Parley.Tests.Elaborator.AProductOverEachPart.AProductOverEachPart
