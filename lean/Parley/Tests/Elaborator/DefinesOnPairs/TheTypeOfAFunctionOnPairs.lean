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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/defines-on-pairs.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.DefinesOnPairs.TheTypeOfAFunctionOnPairs

theorem the_type_of_a_function_on_pairs (q : ℤ) (p : ℤ) (v : ℤ × ℤ → ℤ) (hD1 : ∀ x : ℤ, ∀ y : ℤ, v (x, y) = q * x - p * y) :
    Set.MapsTo v ((Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℤ)) (Set.univ : Set ℤ) := by
  -- 1. proof
  have s1 : ∀ z ∈ (Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℤ), True := by
    intro z hK1
    -- 1.1. obtain x, y: thm:product-set-members, from K1
    obtain ⟨x, _, y, _, s1_1⟩ := ((Parley.Items.Stdlib.Sets.thm_product_set_members (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (z := z))).mp hK1
    -- 1.2. membership, from D1
    -- 1.3. substitute z = (x, y) (line 1.1) into line 1.2
    exact trivial
  -- 2. mun:function-into, from 1
  exact (Parley.Items.Stdlib.Functions.mun_function_into (E := v) (X := (Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (by intro x _; exact Set.mem_univ _))

end Parley.Tests.Elaborator.DefinesOnPairs.TheTypeOfAFunctionOnPairs
