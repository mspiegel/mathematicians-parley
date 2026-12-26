module

public import Mathlib.Basic.SProd
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-product-over-a-range-obtained.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AProductOverARangeObtained.AMemberOfARangeObtained

theorem a_member_of_a_range_obtained (n : ℤ) (hH1 : 0 < n) (z : ℤ × ℤ) (hH2 : z ∈ (Set.Icc (1 : ℤ) n : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) n : Set ℤ)) :
    (∃ x : ℤ, x ∈ Finset.Icc 1 n ∧ (∃ y : ℤ, y ∈ Finset.Icc 1 n ∧ z = (x, y))) := by
  -- 1. obtain x, y: thm:product-set-members, from H2
  obtain ⟨x, s1a_obtained, y, s1b_obtained, s1c⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (Y := (Set.Icc (1 : ℤ) n : Set ℤ)) (z := z))).mp hH2
  have s1a : x ∈ Finset.Icc (1 : ℤ) n := Finset.mem_Icc.mpr s1a_obtained
  have s1b : y ∈ Finset.Icc (1 : ℤ) n := Finset.mem_Icc.mpr s1b_obtained
  -- 2. exhibit, from 1
  exact ⟨x, s1a, y, s1b, s1c⟩

end Parley.Tests.Elaborator.AProductOverARangeObtained.AMemberOfARangeObtained
