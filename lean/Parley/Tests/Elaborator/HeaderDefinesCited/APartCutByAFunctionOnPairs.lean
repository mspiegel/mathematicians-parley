module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.SProd
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/header-defines-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.HeaderDefinesCited.APartCutByAFunctionOnPairs

theorem a_part_cut_by_a_function_on_pairs (P : Set (ℤ × ℤ)) (hH1 : P ⊆ (Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℤ)) (v : ℤ × ℤ → ℤ) (hD1 : ∀ x : ℤ, ∀ y : ℤ, v (x, y) = 5 * x - 3 * y) :
    {z ∈ P | v z < 0}.encard ≤ P.encard := by
  set! L : Set (ℤ × ℤ) := {z ∈ P | v z < 0} with hD2
  change L.encard ≤ P.encard
  -- 1. mun:set-builder-subset, from D2
  have s1 : L ⊆ P := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => v z < 0)) (X := P))
  -- 2. mun:card-subset, from 1
  exact (Parley.Items.Stdlib.Counting.mun_card_subset (A := L) (B := P) s1)

end Parley.Tests.Elaborator.HeaderDefinesCited.APartCutByAFunctionOnPairs
