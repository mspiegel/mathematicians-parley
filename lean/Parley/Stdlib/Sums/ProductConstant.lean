module

public import Sets
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/sums.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sums.ProductConstant

theorem product_constant {α : Type*} [Nonempty α] (X : Set α) (hH2 : X.Finite) (c : ℝ) :
    (∏ᶠ x ∈ X, (c : ℝ)) = c ^ X.ncard := by
  -- 1. proof
  have s1 : ∀ Y ∈ 𝒫 X, 0 ≤ (Y.ncard : ℤ) := by
    intro Y hK
    -- 1.1. mun:finite-part, from H2, K
    have s1_1 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := X) (Y := Y) hH2 hK)
    -- 1.2. mun:card-nat0 X := Y, from 1.1
    exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := Y) s1_1)
  -- 2. induction on Y starting at ∅
  have r89_1 : X.Finite := by exact hH2
  have r89_2 : ∀ Y ∈ 𝒫 X, 0 ≤ (Y.ncard : ℤ) := by exact s1
  have s2 : ∀ Y ∈ 𝒫 X, (∏ᶠ x ∈ Y, (c : ℝ)) = c ^ Y.ncard := by
    refine LeanBridges.Sets.subset_induction hH2 ?_ ?_
    · skip
      -- 2.1. mun:product-empty
      have s2_1 : (∏ᶠ x ∈ (∅ : Set α), (c : ℝ)) = 1 := by exact (Parley.Items.Stdlib.Sums.mun_product_empty (X := Set.univ) (t := (fun x : α => c)))
      -- 2.2. algebra
      have s2_2 : c ^ 0 = 1 := by ring1
      -- 2.3. substitute
      have r101_1 : ((∅ : Set α).ncard : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.mun_card_empty (α := α))
      have s2_3 : c ^ (∅ : Set α).ncard = 1 := by
        have c1 : 0 = ((∅ : Set α).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_empty (α := α)).symm
        have row1 : c ^ (∅ : Set α).ncard = 1 := by
          have e_nat : 0 = (∅ : Set α).ncard := by exact_mod_cast c1
          exact Eq.subst (motive := (fun t : ℕ => c ^ t = 1)) e_nat s2_2
        exact row1
      -- 2.4. transitivity, from 2.1, 2.3
      have r107_1 : ((∅ : Set α).ncard : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.mun_card_empty (α := α))
      exact Eq.trans s2_1 s2_3.symm
    · intro Y hK hIH
      intro a hK1
      -- 2.5. def:difference u := a, Y := X, Z := Y, from K1
      have s2_5 : a ∈ X ∧ ¬ a ∈ Y := ⟨by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := X) (Z := Y) (u := a))).mp hK1).1, by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := X) (Z := Y) (u := a))).mp hK1).2⟩
      -- 2.6. mun:finite-part, from H2, K
      have s2_6 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := X) (Y := Y) hH2 hK)
      -- 2.7. mun:product-add-one, from K, 2.5, 2.6
      have s2_7 : (∏ᶠ x ∈ (Y ∪ ({a} : Set α)), (c : ℝ)) = (∏ᶠ x ∈ Y, (c : ℝ)) * c := by exact (Parley.Items.Stdlib.Sums.mun_product_add_one (t := (fun x : α => c)) (X := X) (Y := Y) (a := a) hK s2_6 s2_5.1 s2_5.2)
      -- 2.8. mun:card-nat0 X := Y, from 2.6
      have s2_8 : 0 ≤ (Y.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := Y) s2_6)
      -- 2.9. mun:exponent-step a := c, m := |Y|, from 2.8
      have s2_9 : c ^ (Y.ncard + 1) = c ^ Y.ncard * c := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := c) (m := (Y.ncard : ℤ)) s2_8)
      -- 2.10. substitute ∏(x ∈ Y) c = c^|Y| (IH) into line 2.7
      have r131_1 : 0 ≤ (Y.ncard : ℤ) := by exact s2_8
      have s2_10 : (∏ᶠ x ∈ (Y ∪ ({a} : Set α)), (c : ℝ)) = c ^ Y.ncard * c := Eq.subst (motive := (fun t : ℝ => (∏ᶠ x ∈ (Y ∪ ({a} : Set α)), (c : ℝ)) = t * c)) hIH s2_7
      -- 2.11. transitivity, from 2.10, 2.9
      have r135_1 : 0 ≤ (Y.ncard : ℤ) := by exact s2_8
      have s2_11 : (∏ᶠ x ∈ (Y ∪ ({a} : Set α)), (c : ℝ)) = c ^ (Y.ncard + 1) := by exact Eq.trans s2_10 s2_9.symm
      -- 2.12. substitute
      have r139_1 : ((Y ∪ ({a} : Set α)).ncard : ℤ) = (Y.ncard : ℤ) + 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_add_one (X := Y) (a := a) s2_6 s2_5.2)
      have r139_2 : 0 ≤ (Y.ncard : ℤ) := by exact s2_8
      have c1 : (Y.ncard : ℤ) + 1 = ((Y ∪ ({a} : Set α)).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_add_one (X := Y) (a := a) s2_6 s2_5.2).symm
      have row1 : (∏ᶠ x ∈ (Y ∪ ({a} : Set α)), (c : ℝ)) = c ^ (Y ∪ ({a} : Set α)).ncard := by
        have e_nat : Y.ncard + 1 = (Y ∪ ({a} : Set α)).ncard := by exact_mod_cast c1
        exact Eq.subst (motive := (fun t : ℕ => (∏ᶠ x ∈ (Y ∪ ({a} : Set α)), (c : ℝ)) = c ^ t)) e_nat s2_11
      exact row1
  -- 3. instantiate Y := X in line 2
  have r146_1 : X ⊆ X := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := X))
  have r146_2 : 0 ≤ (X.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := X) hH2)
  exact (s2 X r146_1)

end Parley.Stdlib.Sums.ProductConstant
