module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Counting.CardNonempty

/-! Written from proofs/wiedijk/ramsey.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Ramsey.TwoPointParts

lemma two_point_parts {α : Type*} [Nonempty α] (W : Set α) (v : α) (hH2 : ¬ v ∈ W) (Y : Set α) (hH3 : Y ⊆ W ∪ ({v} : Set α)) (hH4 : (Y.ncard : ℤ) = 2) :
    (Y ⊆ W ∨ (∃ w ∈ W, Y = ({v, w} : Set α))) := by
  -- 1. calculation
  have s1 : (W ∪ ({v} : Set α)) \ ({v} : Set α) = W := by
    calc (W ∪ ({v} : Set α)) \ ({v} : Set α) = W \ ({v} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_difference_of_union (Y := W) (a := v))
      _ = W := by exact (Parley.Items.Stdlib.Sets.mun_difference_absent (Y := W) (a := v) hH2)
  -- 2. mun:difference-shrinks, from H3
  have s2 : Y \ ({v} : Set α) ⊆ (W ∪ ({v} : Set α)) \ ({v} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_difference_shrinks (X := W ∪ ({v} : Set α)) (Y := Y) (Z := ({v} : Set α)) hH3)
  -- 3. substitute (W ∪ {v}) ∖ {v} = W (line 1) into line 2
  have s3 : Y \ ({v} : Set α) ⊆ W := Eq.subst (motive := (fun t : Set α => Y \ ({v} : Set α) ∈ 𝒫 t)) s1 s2
  -- 4. axi:excluded-middle P := v ∈ Y
  have s4 : v ∈ Y ∨ ¬ v ∈ Y := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := v ∈ Y))
  -- 5. cases, from 4
  rcases s4 with hC1 | hC2
  · skip
    -- 5.1. calculation
    have s5_1 : (Y.ncard : ℤ) = 1 + 1 := by
      calc (Y.ncard : ℤ) = 2 := hH4
        _ = 1 + 1 := by norm_num
    -- 5.2. mun:card-remove X := Y, a := v, k := 1, from C1, 5.1
    have s5_2 : ((Y \ ({v} : Set α)).ncard : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_remove (X := Y) (a := v) hC1 (k := (1 : ℤ)) (by norm_num) s5_1)
    -- 5.3. obtain w: mun:card-nonempty X := Y ∖ {v}, k := 0, from 5.2
    obtain ⟨w, s5_3, _⟩ := (Parley.Stdlib.Counting.CardNonempty.card_nonempty (X := Y \ ({v} : Set α)) (k := (0 : ℤ)) (by norm_num) (by simpa only [zero_add, Int.cast_zero] using s5_2))
    -- 5.4. mun:remove-member u := w, a := v, from 5.3
    have s5_4a : w ∈ Y := by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := Y) (a := v) (u := w))).mp s5_3).1
    have s5_4b : ¬ w = v := by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := Y) (a := v) (u := w))).mp s5_3).2
    -- 5.5. mun:in-subset, from 3, 5.3
    have s5_5 : w ∈ W := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := Y \ ({v} : Set α)) (Y := W) (u := w) s3 s5_3)
    -- 5.6. mun:card-two a := v, b := w, from C1, H4, 5.4
    have s5_6 : Y = ({v, w} : Set α) := by exact (Parley.Items.Stdlib.Counting.mun_card_two (Y := Y) (a := v) (b := w) hH4 hC1 s5_4a (Ne.symm s5_4b))
    -- 5.7. exhibit, from 5.5, 5.6
    have s5_7 : ∃ w ∈ W, Y = ({v, w} : Set α) := ⟨w, s5_5, s5_6⟩
    -- 5.8. mun:or-right, from 5.7
    exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := Y ⊆ W) (Q := ∃ w ∈ W, Y = ({v, w} : Set α)) s5_7)
  · skip
    -- 5.9. mun:subset-into-difference, from C2, H3
    have s5_9 : Y ⊆ (W ∪ ({v} : Set α)) \ ({v} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_subset_into_difference (X := W ∪ ({v} : Set α)) (Y := Y) (a := v) hH3 hC2)
    -- 5.10. substitute (W ∪ {v}) ∖ {v} = W (line 1) into line 5.9
    have s5_10 : Y ⊆ W := Eq.subst (motive := (fun t : Set α => Y ∈ 𝒫 t)) s1 s5_9
    -- 5.11. mun:or-left, from 5.10
    exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := Y ⊆ W) (Q := ∃ w ∈ W, Y = ({v, w} : Set α)) s5_10)

end Parley.Proofs.Wiedijk.Ramsey.TwoPointParts
