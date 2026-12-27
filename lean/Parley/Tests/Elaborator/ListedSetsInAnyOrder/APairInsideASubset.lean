module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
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
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/listed-sets-in-any-order.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ListedSetsInAnyOrder.APairInsideASubset

theorem a_pair_inside_a_subset {α : Type*} [Nonempty α] (X : Set α) (u : α) (hH2 : u ∈ X) (w : α) (hH3 : w ∈ X) :
    ({w, u} : Set α) ⊆ X := by
  -- 1. mun:pair-subset a := u, b := w, from H2, H3
  (have hyp := (Parley.Items.Stdlib.Sets.mun_pair_subset (X := X) (a := u) (b := w) hH2 hH3); simp only [Set.mem_powerset_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.insert_subset_iff, Set.singleton_subset_iff] at hyp ⊢; tauto)

end Parley.Tests.Elaborator.ListedSetsInAnyOrder.APairInsideASubset
