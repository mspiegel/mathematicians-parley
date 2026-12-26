module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Counting.CardNonempty

/-! Written from proofs/setmm/two-elements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.TwoElements.TwoElements

theorem two_elements {α : Type*} [Nonempty α] (V : Set α) :
    (V.encard = ((2 : ℕ) : ℕ∞) ↔ (∃ a ∈ V, ∃ b ∈ V, ¬ a = b ∧ V = ({a, b} : Set α))) := by
  -- the theorem. both directions
  constructor
  · skip
    intro hC1
    -- 1. calculation
    have s1 : (V.ncard : ℤ) = 1 + 1 := by
      calc (V.ncard : ℤ) = 2 := by (have hyp := hC1; simp only [← Set.Finite.cast_ncard_eq ((Set.finite_of_encard_eq_coe hC1 : (V : Set α).Finite))] at hyp ⊢; exact_mod_cast hyp)
        _ = 1 + 1 := by norm_num
    -- 2. obtain b: mun:card-nonempty X := V, k := 1, from 1
    obtain ⟨b, s2, _⟩ := (Parley.Stdlib.Counting.CardNonempty.card_nonempty (X := V) (k := (1 : ℤ)) (by norm_num) s1)
    -- 3. mun:card-remove X := V, a := b, k := 1, from 1, 2
    have s3 : ((V \ ({b} : Set α)).ncard : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_remove (X := V) (a := b) s2 (k := (1 : ℤ)) (by norm_num) s1)
    -- 4. obtain a: mun:card-nonempty X := V ∖ {b}, k := 0, from 3
    obtain ⟨a, s4, _⟩ := (Parley.Stdlib.Counting.CardNonempty.card_nonempty (X := V \ ({b} : Set α)) (k := (0 : ℤ)) (by norm_num) (by simpa only [zero_add, Int.cast_zero] using s3))
    -- 5. mun:remove-member u := a, Y := V, a := b, from 4
    have s5a : a ∈ V := by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := V) (a := b) (u := a))).mp s4).1
    have s5b : ¬ a = b := by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := V) (a := b) (u := a))).mp s4).2
    -- 6. mun:card-remove X := V ∖ {b}, k := 0, from 3, 4
    have s6 : (((V \ ({b} : Set α)) \ ({a} : Set α)).ncard : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.mun_card_remove (X := V \ ({b} : Set α)) (a := a) s4 (k := (0 : ℤ)) (by norm_num) (by simpa only [zero_add, Int.cast_zero] using s3))
    -- 7. proof
    have s7 : ∀ t ∈ V, t ∈ ({a, b} : Set α) := by
      intro t hK1
      -- 7.1. axi:excluded-middle P := t = b
      have s7_1 : t = b ∨ ¬ t = b := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := t = b))
      -- 7.2. cases, from 7.1
      rcases s7_1 with hC2 | hC3
      · skip
        -- 7.2.1. mun:or-right P := t = a, Q := t = b, from C2
        have s7_2_1 : t = a ∨ t = b := by exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := t = a) (Q := t = b) hC2)
        -- 7.2.2. def:pair x := t, u := a, w := b, from 7.2.1
        exact ((Parley.Items.Stdlib.Sets.def_pair (u := a) (w := b) (x := t))).mpr s7_2_1
      · skip
        -- 7.2.3. mun:remove-member u := t, Y := V, a := b, from C3, K1
        have s7_2_3 : t ∈ V \ ({b} : Set α) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := V) (a := b) (u := t))).mpr ⟨hK1, hC3⟩
        -- 7.2.4. axi:excluded-middle P := t = a
        have s7_2_4 : t = a ∨ ¬ t = a := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := t = a))
        -- 7.2.5. cases, from 7.2.4
        rcases s7_2_4 with hC4 | hC5
        · skip
          -- 7.2.5.1. mun:or-left P := t = a, Q := t = b, from C4
          have s7_2_5_1 : t = a ∨ t = b := by exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := t = a) (Q := t = b) hC4)
          -- 7.2.5.2. def:pair x := t, u := a, w := b, from 7.2.5.1
          exact ((Parley.Items.Stdlib.Sets.def_pair (u := a) (w := b) (x := t))).mpr s7_2_5_1
        · skip
          -- 7.2.5.3. mun:remove-member u := t, Y := V ∖ {b}, from C5, 7.2.3
          have s7_2_5_3 : t ∈ (V \ ({b} : Set α)) \ ({a} : Set α) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := V \ ({b} : Set α)) (a := a) (u := t))).mpr ⟨s7_2_3, hC5⟩
          -- 7.2.5.4. substitute
          have s7_2_5_4 : t ∈ (∅ : Set α) := by
            have c1 : (V \ ({b} : Set α)) \ ({a} : Set α) = ∅ := by exact (Parley.Items.Stdlib.Counting.mun_card_zero (X := (V \ ({b} : Set α)) \ ({a} : Set α)) (by (have hyp := s6; rw [← Set.Finite.cast_ncard_eq (((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := s3; rw [h0] at hyp; exact ne_of_lt ((by norm_num : 0 < 1)) (by exact_mod_cast hyp))).subset (fun _ hyp => hyp.1) : ((V \ ({b} : Set α)) \ ({a} : Set α) : Set α).Finite))]; exact_mod_cast hyp)))
            have row1 : t ∈ (∅ : Set α) := Eq.subst (motive := (fun u : Set α => t ∈ u)) c1 s7_2_5_3
            exact row1
          -- 7.2.5.5. inspection
          have s7_2_5_5 : ¬ t ∈ (∅ : Set α) := Set.notMem_empty _
          exact absurd s7_2_5_4 s7_2_5_5
    -- 8. def:subset X := V, Y := {a, b}, from 7
    have s8 : V ⊆ ({a, b} : Set α) := ((Parley.Items.Stdlib.Sets.def_subset (X := V) (Y := ({a, b} : Set α)))).mpr s7
    -- 9. mun:pair-subset X := V, from 2, 5
    have s9 : ({a, b} : Set α) ⊆ V := by exact (Parley.Items.Stdlib.Sets.mun_pair_subset (X := V) (a := a) (b := b) s5a s2)
    -- 10. mun:subset-antisymmetric X := V, Y := {a, b}, from 8, 9
    have s10 : V = ({a, b} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_subset_antisymmetric (X := V) (Y := ({a, b} : Set α)) s8 s9)
    -- 11. exhibit, from 2, 5, 10
    exact ⟨b, s2, a, s5a, ⟨Ne.symm s5b, by (have hyp := s10; ext x; rw [Set.ext_iff] at hyp; specialize hyp x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyp ⊢; tauto)⟩⟩
  · skip
    intro hC6
    -- 12. obtain c, d from C6
    obtain ⟨c, s12a, d, s12b, ⟨s12c, s12d⟩⟩ := hC6
    -- 13. calculation
    calc V.encard = ((({c, d} : Set α).ncard : ℕ) : ℕ∞) := by (have hyp := congrArg (fun t : Set α => t.encard) s12d; simp only [← Set.Finite.cast_ncard_eq ((Set.toFinite _ : (({c, d} : Set α) : Set α).Finite))] at hyp ⊢; exact_mod_cast hyp)
      _ = ((2 : ℕ) : ℕ∞) := by exact_mod_cast ((Parley.Items.Stdlib.Counting.mun_card_pair_distinct (u := c) (w := d))).mp s12c

end Parley.Proofs.Setmm.TwoElements.TwoElements
