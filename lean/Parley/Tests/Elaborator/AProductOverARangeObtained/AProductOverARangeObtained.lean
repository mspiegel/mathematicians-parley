module

public import Sums
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sums
public import Parley.Tests.Elaborator.AProductOverARangeObtained.ASizeBesideAProduct

/-! Written from tests/elaborator/a-product-over-a-range-obtained.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AProductOverARangeObtained.AProductOverARangeObtained

theorem a_product_over_a_range_obtained (n : ℤ) (hH1 : 0 < n) :
    (∃ k : ℤ, 0 ≤ k ∧ (((Set.Icc (1 : ℤ) n : Set ℤ).ncard : ℤ) = k ∧ (∏ x ∈ Finset.Icc (1 : ℤ) n, (x : ℤ)) < (∏ x ∈ Finset.Icc (1 : ℤ) n, (x : ℤ)) + 1)) := by
  -- 1. mun:range-in-integers
  have s1 : (Set.Icc (1 : ℤ) n : Set ℤ) ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_in_integers (a := (1 : ℤ)) (b := n))
  -- 2. mun:range-finite
  have s2 : (Set.Icc (1 : ℤ) n : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := n))
  -- 3. obtain k: thm:a-size-beside-a-product, from 1, 2
  obtain ⟨k, s3a, ⟨s3b, s3c_obtained⟩⟩ := (Parley.Tests.Elaborator.AProductOverARangeObtained.ASizeBesideAProduct.a_size_beside_a_product (X := (Set.Icc (1 : ℤ) n : Set ℤ)) s1 s2)
  have s3c : (∏ x ∈ Finset.Icc (1 : ℤ) n, (x : ℤ)) < (∏ x ∈ Finset.Icc (1 : ℤ) n, (x : ℤ)) + 1 := by (have hyp := s3c_obtained; simp only [LeanBridges.Sums.finprod_Icc] at hyp; exact hyp)
  -- 4. exhibit, from 3
  exact ⟨k, s3a, ⟨s3b, s3c⟩⟩

end Parley.Tests.Elaborator.AProductOverARangeObtained.AProductOverARangeObtained
