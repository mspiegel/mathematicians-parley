module

public import Sets
public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/an-induction-over-parts-in-a-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnInductionOverPartsInASet.AnInductionOverPartsInASet

theorem an_induction_over_parts_in_a_set {α : Type*} [Nonempty α] (T : Set α) (Y : Set α) (hH3 : Y.Finite) :
    (∀ W ∈ 𝒫 Y, {σ ∈ T | σ ∈ W} ⊆ T) := by
  -- 1. induction on W starting at ∅
  have r10_1 : Y.Finite := by exact hH3
  refine LeanBridges.Sets.subset_induction hH3 ?_ ?_
  · skip
    -- 1.1. mun:set-builder-subset
    exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun σ : α => σ ∈ (∅ : Set α))) (X := T))
  · intro W hK1 hIH
    intro b hK2
    -- 1.2. mun:set-builder-subset
    exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun σ : α => σ ∈ W ∪ ({b} : Set α))) (X := T))

end Parley.Tests.Elaborator.AnInductionOverPartsInASet.AnInductionOverPartsInASet
