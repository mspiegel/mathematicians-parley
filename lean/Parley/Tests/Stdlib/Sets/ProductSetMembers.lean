module

public import Mathlib.Basic.SProd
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sets

/-! Written from tests/stdlib/sets.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sets.ProductSetMembers

theorem product_set_members (z : ℤ × ℤ) (hH1 : z ∈ (Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℤ)) :
    (∃ x : ℤ, ∃ y : ℤ, z = (x, y)) := by
  -- 1. thm:sets-product-set-members, from H1
  have hI : ∃ x : ℤ, ∃ y : ℤ, z = (x, y) := by (have hyp := (((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (z := z))).mp hH1); simp only [Set.mem_univ, true_and] at hyp; exact hyp)
  exact hI

end Parley.Tests.Stdlib.Sets.ProductSetMembers
