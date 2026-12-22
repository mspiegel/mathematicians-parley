module

public import Functions
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Polynomials.ProductOfLinearFactorsComplex

theorem product_of_linear_factors_complex (m : ℤ) (hH1 : 0 ≤ m) (p : ℤ → ℂ) (q : ℤ → ℂ) :
    (∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) m : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, (∏ x ∈ Finset.Icc (1 : ℤ) m, (t * p x - q x : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℂ)))) := by
  -- the theorem. induction on j starting at 0
  have hG : ∀ j : ℤ, 0 ≤ j → j ≤ m → (∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) j : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, (∏ x ∈ Finset.Icc (1 : ℤ) j, (t * p x - q x : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)))) := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      intro hC1
      set e : ℤ → ℂ := fun k : ℤ => (1 : ℂ) with hD1
      -- 1. membership, from D1
      -- 2. mun:function-into, from 1
      -- 3. def:range-between k := 0, a := 0, b := 0
      have s3 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (0 : ℤ) := ((Parley.Items.Stdlib.Sums.def_range_between (k := (0 : ℤ)) (a := (0 : ℤ)) (b := (0 : ℤ)))).mpr ⟨by norm_num, by norm_num⟩
      -- 4. D1, from 3
      have s4 : e 0 = 1 := by simp (disch := omega) only [hD1]
      -- 5. proof
      have s5 : ∀ t : ℂ, (∏ x ∈ Finset.Icc (1 : ℤ) (0 : ℤ), (t * p x - q x : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (e k * t ^ k.toNat : ℂ)) := by
        intro t
        -- 5.1. proof
        -- what this block shows, Lean's types give
        -- 5.2. proof
        -- what this block shows, Lean's types give
        -- 5.3. calculation
        calc (∏ x ∈ Finset.Icc (1 : ℤ) (0 : ℤ), (t * p x - q x : ℂ)) = 1 := by exact (Parley.Items.Stdlib.Sums.mun_product_empty_range_complex (t := (fun x : ℤ => t * p x - q x)) (a := (1 : ℤ)) (b := (0 : ℤ)) (by norm_num))
          _ = 1 * t ^ 0 := by
              refine (show 1 = 1 * t ^ 0 ↔ 1 = t ^ 0 by simp only [one_mul]).mpr ?_
              ring1
          _ = e 0 * t ^ 0 := congrArg (fun u : ℂ => u * t ^ 0) s4.symm
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (e k * t ^ k.toNat : ℂ)) := by
              have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (e b * t ^ b.toNat : ℂ)) = e 0 * t ^ 0 := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single_complex (t := (fun k : ℤ => e k * t ^ k.toNat)) (a := (0 : ℤ))))
              exact hI.symm
      -- 6. exhibit, from 2, 5
      exact ⟨e, Set.mapsTo_univ _ _, s5⟩
    | succ j hK4 hIH =>
      intro hC2
      -- 7. inequalities, from C2
      have s7 : j ≤ m := by linarith only [hC2]
      -- 8. mun:modus-ponens, from IH, 7
      have s8 : ∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) j : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, (∏ x ∈ Finset.Icc (1 : ℤ) j, (t * p x - q x : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ))) := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := j ≤ m) (Q := ∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) j : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ t : ℂ, (∏ x ∈ Finset.Icc (1 : ℤ) j, (t * p x - q x : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)))) hIH s7)
      -- 9. obtain c from line 8
      obtain ⟨c, _, s9⟩ := s8
      -- 10. def:range-between k := j + 1, a := 1, b := m
      have r680_1 : 1 ≤ j + 1 := by linarith only [hK4]
      have r680_2 : j + 1 ≤ m := by exact hC2
      have s10 : j + 1 ∈ Finset.Icc (1 : ℤ) m := ((Parley.Items.Stdlib.Sums.def_range_between (k := j + 1) (a := (1 : ℤ)) (b := m))).mpr ⟨r680_1, r680_2⟩
      -- 11. mun:function-value f := p, from 10
      -- 12. mun:function-value f := q, from 10
      set u : ℤ → ℂ := fun k : ℤ => @ite _ (1 ≤ k) (Classical.propDecidable (1 ≤ k)) (c (k - 1)) 0 with hD2
      set v : ℤ → ℂ := fun k : ℤ => @ite _ (k ≤ j) (Classical.propDecidable (k ≤ j)) (c k) 0 with hD3
      set d : ℤ → ℂ := fun k : ℤ => u k * p (j + 1) - v k * q (j + 1) with hD4
      -- 13. proof
      -- what this block shows, Lean's types give
      -- 14. mun:function-into, from 13
      -- 15. proof
      -- what this block shows, Lean's types give
      -- 16. mun:function-into, from 15
      -- 17. membership, from D4, 11, 12, 14, 16
      -- 18. mun:function-into, from 17
      -- 19. def:range-between k := 0, a := 0, b := j + 1
      have r790_1 : 0 ≤ j + 1 := by linarith only [hK4]
      have s19 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (j + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := (0 : ℤ)) (a := (0 : ℤ)) (b := j + 1))).mpr ⟨by norm_num, r790_1⟩
      -- 20. D2, from 19
      have r794_1 : ¬ (1 : ℤ) ≤ 0 := by norm_num
      have s20 : u 0 = 0 := by simp (disch := omega) only [hD2, ↓ite_eq_right r794_1]
      -- 21. def:range-between k := j + 1, a := 0, b := j + 1
      have r798_1 : 0 ≤ j + 1 := by linarith only [hK4]
      have r798_2 : j + 1 ≤ j + 1 := by linarith
      have s21 : j + 1 ∈ Finset.Icc (0 : ℤ) (j + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := j + 1) (a := (0 : ℤ)) (b := j + 1))).mpr ⟨r798_1, r798_2⟩
      -- 22. D3, from 21
      have r803_1 : ¬ j + 1 ≤ j := by linarith
      have s22 : v (j + 1) = 0 := by simp (disch := omega) only [hD3, ↓ite_eq_right r803_1]
      -- 23. proof
      have s23 : ∀ k : ℤ, k ∈ Finset.Icc 0 j → v k = c k := by
        intro k hK7
        have hK7_bounds := Finset.mem_Icc.mp hK7
        -- 23.1. mun:range-bounds a := 0, b := j, from K7
        have s23_1 : k ≤ j := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := j) (k := k) hK7)
        -- 23.2. D3, from 23.1
        have r814_1 : k ∈ Finset.Icc (0 : ℤ) (j + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_extended (a := (0 : ℤ)) (b := j) (k := k) hK7)
        simp (disch := omega) only [hD3, ↓ite_eq_left s23_1]
      -- 24. proof
      have s24 : ∀ t : ℂ, (∏ x ∈ Finset.Icc (1 : ℤ) (j + 1), (t * p x - q x : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (d k * t ^ k.toNat : ℂ)) := by
        intro t
        -- 24.1. instantiate t := t in line 9
        have s24_1 : (∏ x ∈ Finset.Icc (1 : ℤ) j, (t * p x - q x : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)) := by exact (s9 t)
        -- 24.2. proof
        -- what this block shows, Lean's types give
        -- 24.3. membership, from 11
        -- 24.4. proof
        -- what this block shows, Lean's types give
        -- 24.5. proof
        -- what this block shows, Lean's types give
        -- 24.6. proof
        have s24_6 : ∀ k : ℤ, k ∈ Finset.Icc 0 j → p (j + 1) * t * (c k * t ^ k.toNat) = p (j + 1) * c k * t ^ (k + 1).toNat := by
          intro k hK12
          have hK12_bounds := Finset.mem_Icc.mp hK12
          -- 24.6.1. mun:exponent-step a := t, m := k
          have s24_6_1 : t ^ (k + 1).toNat = t ^ k.toNat * t := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := t) (m := k) (le_trans (by norm_num) (Finset.mem_Icc.mp hK12).1))
          -- 24.6.2. calculation
          calc p (j + 1) * t * (c k * t ^ k.toNat) = p (j + 1) * c k * (t ^ k.toNat * t) := by ring1
            _ = p (j + 1) * c k * t ^ (k + 1).toNat := congrArg (fun w : ℂ => p (j + 1) * c k * w) s24_6_1.symm
        -- 24.7. proof
        -- what this block shows, Lean's types give
        -- 24.8. proof
        -- what this block shows, Lean's types give
        -- 24.9. proof
        -- what this block shows, Lean's types give
        -- 24.10. proof
        -- what this block shows, Lean's types give
        -- 24.11. proof
        have s24_11 : ∀ k : ℤ, k ∈ Finset.Icc 1 (j + 1) → p (j + 1) * c (k - 1) * t ^ (k - 1 + 1) = u k * p (j + 1) * t ^ k.toNat := by
          intro k hK17
          have hK17_bounds := Finset.mem_Icc.mp hK17
          -- 24.11.1. mun:range-bounds a := 1, b := j + 1, from K17
          have s24_11_1 : 1 ≤ k := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (1 : ℤ)) (b := j + 1) (k := k) hK17)
          -- 24.11.2. def:range-between a := 0, b := j + 1
          have r965_1 : 0 ≤ k := by linarith only [s24_11_1]
          have r965_2 : k ≤ j + 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := j + 1) (k := k) hK17)
          have s24_11_2 : k ∈ Finset.Icc (0 : ℤ) (j + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := k) (a := (0 : ℤ)) (b := j + 1))).mpr ⟨r965_1, r965_2⟩
          -- 24.11.3. D2, from 24.11.1, 24.11.2
          have s24_11_3 : u k = c (k - 1) := by simp (disch := omega) only [hD2, ↓ite_eq_left s24_11_1]
          -- 24.11.4. algebra
          have s24_11_4 : k - 1 + 1 = k := by ring1
          -- 24.11.5. membership, from 24.11.4
          have s24_11_5 : 0 ≤ k - 1 + 1 := le_of_le_of_eq (le_trans (by norm_num) (Finset.mem_Icc.mp hK17).1) (s24_11_4).symm
          -- 24.11.6. calculation
          have r979_1 : 0 ≤ k - 1 + 1 := by exact s24_11_5
          have r979_2 : k ∈ Finset.Icc (0 : ℤ) (j + 1) := by exact s24_11_2
          calc p (j + 1) * c (k - 1) * t ^ (k - 1 + 1) = p (j + 1) * c (k - 1) * t ^ k.toNat := by (have h := congrArg (fun w : ℤ => p (j + 1) * c (k - 1) * t ^ w) s24_11_4; simp only [parley_zpow_toNat (n := k - 1 + 1) (h := s24_11_5), parley_zpow_toNat (n := k) (h := le_trans (by norm_num) s24_11_1)] at h ⊢; exact_mod_cast h)
            _ = p (j + 1) * u k * t ^ k.toNat := congrArg (fun w : ℂ => p (j + 1) * w * t ^ k.toNat) s24_11_3.symm
            _ = u k * p (j + 1) * t ^ k.toNat := by ring1
        -- 24.12. proof
        -- what this block shows, Lean's types give
        -- 24.13. proof
        -- what this block shows, Lean's types give
        -- 24.14. proof
        -- what this block shows, Lean's types give
        -- 24.15. proof
        have s24_15 : ∀ k : ℤ, k ∈ Finset.Icc 0 j → v k * q (j + 1) * t ^ k.toNat = q (j + 1) * (c k * t ^ k.toNat) := by
          intro k hK21
          have hK21_bounds := Finset.mem_Icc.mp hK21
          -- 24.15.1. mun:range-extended a := 0, b := j, from K21
          have s24_15_1 : k ∈ Finset.Icc (0 : ℤ) (j + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_extended (a := (0 : ℤ)) (b := j) (k := k) hK21)
          -- 24.15.2. instantiate k := k in line 23, from K21
          have r1031_1 : k ∈ Finset.Icc (0 : ℤ) (j + 1) := by exact s24_15_1
          have s24_15_2 : v k = c k := by exact (s23 k hK21)
          -- 24.15.3. calculation
          have r1035_1 : k ∈ Finset.Icc (0 : ℤ) (j + 1) := by exact s24_15_1
          calc v k * q (j + 1) * t ^ k.toNat = c k * q (j + 1) * t ^ k.toNat := congrArg (fun w : ℂ => w * q (j + 1) * t ^ k.toNat) s24_15_2
            _ = q (j + 1) * (c k * t ^ k.toNat) := by ring1
        -- 24.16. proof
        -- what this block shows, Lean's types give
        -- 24.17. proof
        -- what this block shows, Lean's types give
        -- 24.18. proof
        have s24_18 : ∀ k : ℤ, k ∈ Finset.Icc 0 (j + 1) → u k * p (j + 1) * t ^ k.toNat - v k * q (j + 1) * t ^ k.toNat = d k * t ^ k.toNat := by
          intro k hK24
          have hK24_bounds := Finset.mem_Icc.mp hK24
          -- 24.18.1. D4, from K24
          have s24_18_1 : d k = u k * p (j + 1) - v k * q (j + 1) := by simp (disch := omega) only [hD4]
          -- 24.18.2. calculation
          have r1073_1 : k ∈ Finset.Icc (0 : ℤ) (j + 1) := by exact hK24
          calc u k * p (j + 1) * t ^ k.toNat - v k * q (j + 1) * t ^ k.toNat = (u k * p (j + 1) - v k * q (j + 1)) * t ^ k.toNat := by ring1
            _ = d k * t ^ k.toNat := congrArg (fun w : ℂ => w * t ^ k.toNat) s24_18_1.symm
        -- 24.19. calculation
        have r1083_2 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (j + 1) := by exact s19
        have s24_19 : (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) := by
          calc (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) = u 0 * p (j + 1) * t ^ 0 + (∑ k ∈ Finset.Icc (1 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) := by (have h := (Parley.Items.Stdlib.Sums.mun_sum_first_complex (t := (fun k : ℤ => u k * p (j + 1) * t ^ k.toNat)) (n := j + 1) (add_nonneg (hK4) (by norm_num))); simp only [Int.cast_one, Int.cast_zero, zero_add, Int.reduceToNat] at h ⊢; exact_mod_cast h)
            _ = 0 * p (j + 1) * t ^ 0 + (∑ k ∈ Finset.Icc (1 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) := congrArg (fun w : ℂ => w * p (j + 1) * t ^ 0 + (∑ k ∈ Finset.Icc (1 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ))) s20
            _ = (∑ k ∈ Finset.Icc (1 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) := by ring1
        -- 24.20. calculation
        have s24_20 : p (j + 1) * t * (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) := by
          calc p (j + 1) * t * (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) j, (p (j + 1) * t * (c k * t ^ k.toNat) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled_complex (t := (fun k : ℤ => c k * t ^ k.toNat)) (a := (0 : ℤ)) (b := j) (c := p (j + 1) * t))
            _ = (∑ k ∈ Finset.Icc (0 : ℤ) j, (p (j + 1) * c k * t ^ (k + 1).toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => p (j + 1) * t * (c k * t ^ k.toNat))) (u := (fun k : ℤ => p (j + 1) * c k * t ^ (k + 1).toNat)) (a := (0 : ℤ)) (b := j) s24_6)
            _ = (∑ k ∈ Finset.Icc (1 : ℤ) (j + 1), (p (j + 1) * c (k - 1) * t ^ (k - 1 + 1) : ℂ)) := by (have h := (Parley.Items.Stdlib.Sums.mun_sum_shift_complex (t := (fun k : ℤ => p (j + 1) * c k * t ^ (k + 1).toNat)) (a := (0 : ℤ)) (b := j) (c := (1 : ℤ))); have hb1 : ∀ k ∈ Finset.Icc (1 : ℤ) (j + 1), t ^ (k - 1 + 1) = t ^ ((k - 1 + 1)).toNat := fun k hk => parley_zpow_toNat (t) ((k - 1 + 1)) (by linarith [(Finset.mem_Icc.mp hk).1]); simp +contextual only [hb1, zero_add] at h ⊢; exact_mod_cast h)
            _ = (∑ k ∈ Finset.Icc (1 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => p (j + 1) * c (k - 1) * t ^ (k - 1 + 1))) (u := (fun k : ℤ => u k * p (j + 1) * t ^ k.toNat)) (a := (1 : ℤ)) (b := j + 1) s24_11)
            _ = (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) := s24_19.symm
        -- 24.21. calculation
        have r1102_1 : j ≥ 0 := by linarith only [hK4]
        have r1102_2 : j + 1 ∈ Finset.Icc (0 : ℤ) (j + 1) := by exact s21
        have s24_21 : (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (v k * q (j + 1) * t ^ k.toNat : ℂ)) = q (j + 1) * (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)) := by
          calc (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (v k * q (j + 1) * t ^ k.toNat : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) j, (v k * q (j + 1) * t ^ k.toNat : ℂ)) + v (j + 1) * q (j + 1) * t ^ (j + 1).toNat := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended_complex (t := (fun k : ℤ => v k * q (j + 1) * t ^ k.toNat)) (a := (0 : ℤ)) (n := j) r1102_1)
            _ = (∑ k ∈ Finset.Icc (0 : ℤ) j, (v k * q (j + 1) * t ^ k.toNat : ℂ)) + 0 * q (j + 1) * t ^ (j + 1).toNat := congrArg (fun w : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) j, (v k * q (j + 1) * t ^ k.toNat : ℂ)) + w * q (j + 1) * t ^ (j + 1).toNat) s22
            _ = (∑ k ∈ Finset.Icc (0 : ℤ) j, (v k * q (j + 1) * t ^ k.toNat : ℂ)) := by ring1
            _ = (∑ k ∈ Finset.Icc (0 : ℤ) j, (q (j + 1) * (c k * t ^ k.toNat) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => v k * q (j + 1) * t ^ k.toNat)) (u := (fun k : ℤ => q (j + 1) * (c k * t ^ k.toNat))) (a := (0 : ℤ)) (b := j) s24_15)
            _ = q (j + 1) * (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)) := by
                have hI : q (j + 1) * (∑ d ∈ Finset.Icc (0 : ℤ) j, (c d * t ^ d.toNat : ℂ)) = (∑ d ∈ Finset.Icc (0 : ℤ) j, (q (j + 1) * (c d * t ^ d.toNat) : ℂ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_scaled_complex (t := (fun k : ℤ => c k * t ^ k.toNat)) (a := (0 : ℤ)) (b := j) (c := q (j + 1))))
                exact hI.symm
        -- 24.22. calculation
        have r1114_1 : 1 ≤ j + 1 := by linarith only [hK4]
        calc (∏ x ∈ Finset.Icc (1 : ℤ) (j + 1), (t * p x - q x : ℂ)) = (∏ x ∈ Finset.Icc (1 : ℤ) j, (t * p x - q x : ℂ)) * (t * p (j + 1) - q (j + 1)) := by exact (Parley.Items.Stdlib.Sums.mun_product_extended_complex (t := (fun x : ℤ => t * p x - q x)) (a := (1 : ℤ)) (n := j) r1114_1)
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)) * (t * p (j + 1) - q (j + 1)) := congrArg (fun w : ℂ => w * (t * p (j + 1) - q (j + 1))) s24_1
          _ = p (j + 1) * t * (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)) - q (j + 1) * (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)) := by ring1
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) - q (j + 1) * (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ)) := congrArg (fun w : ℂ => w - q (j + 1) * (∑ k ∈ Finset.Icc (0 : ℤ) j, (c k * t ^ k.toNat : ℂ))) s24_20
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) - (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (v k * q (j + 1) * t ^ k.toNat : ℂ)) := congrArg (fun w : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat : ℂ)) - w) s24_21.symm
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (u k * p (j + 1) * t ^ k.toNat - v k * q (j + 1) * t ^ k.toNat : ℂ)) := by
              have hI : (∑ c ∈ Finset.Icc (0 : ℤ) (j + 1), (u c * p (j + 1) * t ^ c.toNat - v c * q (j + 1) * t ^ c.toNat : ℂ)) = (∑ c ∈ Finset.Icc (0 : ℤ) (j + 1), (u c * p (j + 1) * t ^ c.toNat : ℂ)) - (∑ c ∈ Finset.Icc (0 : ℤ) (j + 1), (v c * q (j + 1) * t ^ c.toNat : ℂ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_difference_complex (t := (fun k : ℤ => u k * p (j + 1) * t ^ k.toNat)) (u := (fun k : ℤ => v k * q (j + 1) * t ^ k.toNat)) (a := (0 : ℤ)) (b := j + 1)))
              exact hI.symm
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), (d k * t ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun k : ℤ => u k * p (j + 1) * t ^ k.toNat - v k * q (j + 1) * t ^ k.toNat)) (u := (fun k : ℤ => d k * t ^ k.toNat)) (a := (0 : ℤ)) (b := j + 1) s24_18)
      -- 25. exhibit, from 18, 24
      exact ⟨d, Set.mapsTo_univ _ _, s24⟩
  -- the suffices line. instantiate j := m in G
  have r595_1 : m ≤ m := by linarith
  exact (hG m hH1 r595_1)

end Parley.Stdlib.Polynomials.ProductOfLinearFactorsComplex
