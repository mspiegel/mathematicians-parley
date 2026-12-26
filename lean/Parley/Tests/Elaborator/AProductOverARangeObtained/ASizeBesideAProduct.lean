module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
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
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-product-over-a-range-obtained.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AProductOverARangeObtained.ASizeBesideAProduct

theorem a_size_beside_a_product (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (hH2 : X.Finite) :
    (∃ m : ℤ, 0 ≤ m ∧ ((X.ncard : ℤ) = m ∧ (∏ᶠ x ∈ X, (x : ℤ)) < (∏ᶠ x ∈ X, (x : ℤ)) + 1)) := by
  -- 1. mun:card-nat0, from H2
  have s1 : 0 ≤ (X.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := X) hH2)
  -- 2. mun:product-integer, from H1, H2
  -- 3. inequalities, from 2
  have s3 : (∏ᶠ x ∈ X, (x : ℤ)) < (∏ᶠ x ∈ X, (x : ℤ)) + 1 := by linarith
  -- 4. exhibit, from 1, 3
  exact ⟨(X.ncard : ℤ), s1, ⟨rfl, s3⟩⟩

end Parley.Tests.Elaborator.AProductOverARangeObtained.ASizeBesideAProduct
