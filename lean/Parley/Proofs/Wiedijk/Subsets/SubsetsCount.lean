module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Subsets.AddElementBijection
public import Parley.Proofs.Wiedijk.Subsets.PowersetSplit
public import Parley.Proofs.Wiedijk.Subsets.PowersetSplitDisjoint
public import Parley.Stdlib.Counting.CardBijection
public import Parley.Stdlib.Counting.CardNonempty

/-! Written from proofs/wiedijk/subsets.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Subsets.SubsetsCount

theorem subsets_count {α : Type*} [Nonempty α] (A : Set α) (n : ℤ) (hH1 : 0 ≤ n) (hH3 : A.encard = ((n.toNat : ℕ) : ℕ∞)) :
    ((𝒫 A).ncard : ℤ) = 2 ^ n.toNat := by
  -- the theorem. induction on k starting at 0
  have hG : ∀ k : ℤ, 0 ≤ k → (∀ X : Set α, X.encard = ((k.toNat : ℕ) : ℕ∞) → ((𝒫 X).ncard : ℤ) = 2 ^ k.toNat) := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      intro X
      intro hC1
      -- 1. mun:card-zero, from C1
      have s1 : X = ∅ := by exact (Parley.Items.Stdlib.Counting.mun_card_zero (X := X) (by simpa only [Int.reduceToNat, Nat.cast_zero] using hC1))
      -- 2. mun:card-singleton x := ∅
      have s2 : (({∅} : Set (Set α)).ncard : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_singleton (x := (∅ : Set α)))
      -- 3. calculation
      have s3 : 𝒫 X = ({∅} : Set (Set α)) := by
        calc 𝒫 X = 𝒫 (∅ : Set α) := congrArg (fun t : Set α => 𝒫 t) s1
          _ = ({∅} : Set (Set α)) := by exact Parley.Items.Stdlib.Sets.mun_powerset_empty
      -- 4. substitute 𝒫X = {∅} (line 3) into line 2
      have s4 : ((𝒫 X).ncard : ℤ) = 1 := Eq.subst (motive := (fun t : Set (Set α) => (t.ncard : ℤ) = 1)) s3.symm s2
      -- 5. calculation
      have s5 : ((𝒫 X).ncard : ℤ) = 2 ^ 0 := by
        calc ((𝒫 X).ncard : ℤ) = 1 := s4
          _ = 2 ^ 0 := by norm_num
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s5
    | succ k hK2 hIH =>
      intro X
      intro hC2
      -- 6. obtain a: mun:card-nonempty, from C2
      obtain ⟨a, s6, _⟩ := (Parley.Stdlib.Counting.CardNonempty.card_nonempty (X := X) (k := k) hK2 (by rw [Set.ncard_def, hC2, ENat.toNat_coe, Int.toNat_of_nonneg (add_nonneg (hK2) (by norm_num))]))
      -- 7. mun:card-remove, from C2, 6
      have s7 : ((X \ ({a} : Set α)).ncard : ℤ) = k := by exact (Parley.Items.Stdlib.Counting.mun_card_remove (X := X) (a := a) s6 (k := k) hK2 (by rw [Set.ncard_def, hC2, ENat.toNat_coe, Int.toNat_of_nonneg (add_nonneg (hK2) (by norm_num))]))
      set U : Set (Set α) := 𝒫 (X \ ({a} : Set α)) with hD1
      have hD1_finite : U.Finite := by rw [hD1]; exact ((Set.finite_of_encard_eq_coe hC2).subset (fun _ h => h.1)).powerset
      set T : Set (Set α) := (fun S : Set α => S ∪ ({a} : Set α)) '' U with hD2
      have hD2_finite : T.Finite := by rw [hD2]; exact (hD1_finite).image _
      -- 8. instantiate X := X ∖ {a} in IH, from D1, 7
      have s8 : (U.ncard : ℤ) = 2 ^ k.toNat := by exact (hIH (X \ ({a} : Set α)) (by (have h := congrArg Int.toNat (s7); rw [Int.toNat_natCast] at h; rw [← Set.Finite.cast_ncard_eq (((Set.finite_of_encard_eq_coe hC2).subset (fun _ h => h.1) : (X \ ({a} : Set α) : Set α).Finite)), h])))
      -- 9. lem:add-element-bijection X := X ∖ {a}, from D1, D2
      have r260_1 : ¬ a ∈ X \ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_not_in_difference (X := X) (a := a))
      have s9 : ∃ g : Set α → Set α, Set.BijOn g U T := by
        simp only [hD1, hD2] at ⊢
        push_cast at ⊢
        (have h := (Parley.Proofs.Wiedijk.Subsets.AddElementBijection.add_element_bijection (X := X \ ({a} : Set α)) (a := a) r260_1); push_cast at h; exact h)
      -- 10. mun:card-bijection X := U, Y := T, m := 2^k, from 8, 9
      have s10 : (T.ncard : ℤ) = 2 ^ k.toNat := by rw [Set.ncard_def, (Parley.Stdlib.Counting.CardBijection.card_bijection (X := U) (Y := T) (m := (2 ^ k.toNat : ℤ)) (pow_nonneg (by norm_num) _) (by (have h := congrArg Int.toNat (s8); rw [Int.toNat_natCast] at h; rw [← Set.Finite.cast_ncard_eq ((hD1_finite : (U : Set (Set α)).Finite)), h])) s9), ENat.toNat_coe, Int.toNat_of_nonneg (pow_nonneg (by norm_num) _)]
      -- 11. lem:powerset-split-disjoint, from D1, D2, 6
      have s11 : U ∩ T = ∅ := by
        simp only [hD1, hD2] at ⊢
        push_cast at ⊢
        (have h := (Parley.Proofs.Wiedijk.Subsets.PowersetSplitDisjoint.powerset_split_disjoint (X := X) (a := a) s6); push_cast at h; exact h)
      -- 12. thm:powerset-split, from D1, D2, 6
      have s12 : 𝒫 X = U ∪ T := by
        simp only [hD1, hD2] at ⊢
        push_cast at ⊢
        (have h := (Parley.Proofs.Wiedijk.Subsets.PowersetSplit.powerset_split (X := X) (a := a) s6); push_cast at h; exact h)
      -- 13. mun:card-disjoint-union X := U, Y := T, m := 2^k, n := 2^k, from 8, 10, 11
      have s13 : ((U ∪ T).ncard : ℤ) = 2 ^ k.toNat + 2 ^ k.toNat := by exact (Parley.Items.Stdlib.Counting.mun_card_disjoint_union (X := U) (Y := T) (m := (2 ^ k.toNat : ℤ)) (pow_nonneg (by norm_num) _) (n := (2 ^ k.toNat : ℤ)) (pow_nonneg (by norm_num) _) (by (have h := congrArg Int.toNat (s8); rw [Int.toNat_natCast] at h; rw [← Set.Finite.cast_ncard_eq ((hD1_finite : (U : Set (Set α)).Finite)), h])) (by (have h := congrArg Int.toNat (s10); rw [Int.toNat_natCast] at h; rw [← Set.Finite.cast_ncard_eq ((hD2_finite : (T : Set (Set α)).Finite)), h])) s11)
      -- 14. substitute 𝒫X = U ∪ T (line 12) into line 13
      have s14 : ((𝒫 X).ncard : ℤ) = 2 ^ k.toNat + 2 ^ k.toNat := Eq.subst (motive := (fun t : Set (Set α) => (t.ncard : ℤ) = 2 ^ k.toNat + 2 ^ k.toNat)) s12.symm s13
      -- 15. calculation
      calc ((𝒫 X).ncard : ℤ) = 2 ^ k.toNat + 2 ^ k.toNat := s14
        _ = 2 ^ k.toNat * 2 := by ring1
        _ = 2 ^ (k + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := k) hK2).symm
  -- the suffices line. instantiate k := n, X := A in G, from H2, H3
  exact (hG n hH1 A hH3)

end Parley.Proofs.Wiedijk.Subsets.SubsetsCount
