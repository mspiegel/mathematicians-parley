module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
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
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting

/-! Written from tests/elaborator/listed-sets-in-any-order.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ListedSetsInAnyOrder.APairCitedInTheOtherOrder

theorem a_pair_cited_in_the_other_order {α : Type*} [Nonempty α] (Y : Set α) (hH2 : (Y.ncard : ℤ) = 2) (v : α) (hH3 : v ∈ Y) (w : α) (hH4 : w ∈ Y) (hH5 : ¬ v = w) :
    Y = ({v, w} : Set α) := by
  -- 1. mun:card-two a := w, b := v, from H2, H3, H4, H5
  (have hyp := (Parley.Items.Stdlib.Counting.mun_card_two (Y := Y) (a := w) (b := v) hH2 hH4 hH3 (Ne.symm hH5)); ext x; rw [Set.ext_iff] at hyp; specialize hyp x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp ⊢; tauto)

end Parley.Tests.Elaborator.ListedSetsInAnyOrder.APairCitedInTheOtherOrder
