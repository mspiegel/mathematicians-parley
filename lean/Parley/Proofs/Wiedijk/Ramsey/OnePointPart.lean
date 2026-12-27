module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Proofs.Wiedijk.Ramsey
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/wiedijk/ramsey.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Ramsey.OnePointPart

lemma one_point_part {α : Type*} [Nonempty α] (X : Set α) (G : Set (Set α)) (hH2 : X.Finite) (hH3 : 1 ≤ (X.ncard : ℤ)) :
    (∃ W ∈ 𝒫 X, 1 ≤ (W.ncard : ℤ) ∧ (∀ Y ∈ 𝒫 W, (Y.ncard : ℤ) = 2 → Y ∈ G)) := by
  -- 1. inequalities, from H3
  have r61_1 : 0 ≤ (X.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := X) hH2)
  have s1 : 0 < (X.ncard : ℤ) := by linarith only [hH3]
  -- 2. mun:card-positive, from 1
  have s2 : ¬ X = ∅ := by exact (Parley.Items.Stdlib.Counting.mun_card_positive (X := X) (by (have hyp := s1; rw [← Set.Finite.cast_ncard_eq ((hH2 : (X : Set α).Finite))]; exact_mod_cast hyp)))
  -- 3. obtain v: mun:nonempty-member, from 2
  obtain ⟨v, s3, _⟩ := (Parley.Items.Stdlib.Sets.mun_nonempty_member (Y := X) s2)
  -- 4. mun:singleton-subset, from 3
  have s4 : ({v} : Set α) ⊆ X := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := X) (a := v) s3)
  -- 5. mun:card-singleton x := v
  have s5 : (({v} : Set α).ncard : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_singleton (x := v))
  -- 6. proof
  have s6 : ∀ Y ∈ 𝒫 ({v} : Set α), (Y.ncard : ℤ) = 2 → Y ∈ G := by
    intro Y hK1
    intro hK2
    -- 6.1. mun:card-subset A := Y, B := {v}, from K1
    have s6_1 : (Y.ncard : ℤ) ≤ (({v} : Set α).ncard : ℤ) := by (have hyp := (Parley.Items.Stdlib.Counting.mun_card_subset (A := Y) (B := ({v} : Set α)) hK1); simp only [← Set.Finite.cast_ncard_eq ((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := hK2; rw [h0] at hyp; exact ne_of_lt ((by norm_num : 0 < 2)) (by exact_mod_cast hyp)) : (Y : Set α).Finite)), ← Set.Finite.cast_ncard_eq ((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := s5; rw [h0] at hyp; exact ne_of_lt ((by norm_num : 0 < 1)) (by exact_mod_cast hyp)) : (({v} : Set α) : Set α).Finite))] at hyp ⊢; exact_mod_cast hyp)
    -- 6.2. substitute |{v}| = 1 (line 5) into line 6.1
    have s6_2 : (Y.ncard : ℤ) ≤ 1 := by
      have e_nat : ({v} : Set α).ncard = 1 := by exact_mod_cast s5
      have e_w : (({v} : Set α).ncard : ℤ) = 1 := by have hyp := congrArg (fun x : ℕ => (x : ℤ)) e_nat; push_cast at hyp ⊢; linear_combination hyp
      exact Eq.subst (motive := (fun t : ℤ => (Y.ncard : ℤ) ≤ t)) e_w s6_1
    -- 6.3. substitute |Y| = 2 (K2) into line 6.2
    have s6_3 : (2 : ℤ) ≤ 1 := by
      have e_nat : Y.ncard = 2 := by exact_mod_cast hK2
      have e_w : (Y.ncard : ℤ) = 2 := by have hyp := congrArg (fun x : ℕ => (x : ℤ)) e_nat; push_cast at hyp ⊢; linear_combination hyp
      (have hyp := Eq.subst (motive := (fun t : ℤ => t ≤ 1)) e_w s6_2; revert hyp; norm_num)
    exact absurd s6_3 (by norm_num)
  -- 7. inequalities
  have s7 : 1 ≤ (({v} : Set α).ncard : ℤ) := by linarith only [s5]
  -- 8. D1, from 6, 7
  have s8 : 1 ≤ (({v} : Set α).ncard : ℤ) ∧ (∀ Y ∈ 𝒫 ({v} : Set α), (Y.ncard : ℤ) = 2 → Y ∈ G) := ⟨s7, s6⟩
  -- 9. exhibit, from 4, 8
  exact ⟨({v} : Set α), s4, s8⟩

end Parley.Proofs.Wiedijk.Ramsey.OnePointPart
