module

public import Functions
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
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
public import Mathlib.Tactic.NormNum.Abs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Derivatives.DerivativeConstant
public import Parley.Stdlib.Derivatives.DerivativeLinear
public import Parley.Stdlib.Derivatives.DerivativePower
public import Parley.Stdlib.Derivatives.DerivativeProductByRule
public import Parley.Stdlib.Derivatives.DerivativeSumByRule
public import Parley.Stdlib.Derivatives.IntervalCentre

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeFiniteSum

theorem derivative_finite_sum (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (a : ℤ → ℝ) (n : ℤ) (hH3 : 0 ≤ n) (h : ℝ → ℝ) (hH4 : Set.MapsTo h D (Set.univ : Set ℝ)) (c : ℝ) (r : ℝ) (hH7 : r > 0) (hH8 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D) (hH9 : ∀ x ∈ D, h x = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (a k * x ^ k.toNat : ℝ))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ))) < ε))) := by
  -- 1. mun:interval-centre a := c, δ := r, from H7
  have s1 : c ∈ (Set.Ioo (c - r) (c + r) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalCentre.interval_centre (a := c) (δ := r) hH7)
  -- 2. mun:in-subset, from H8, 1
  have s2 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - r) (c + r) : Set ℝ)) (Y := D) (u := c) hH8 s1)
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. proof
  have s4 : ∀ N : ℤ, 0 ≤ N → (∀ x ∈ D, True) := by
    intro N hJ2
    intro x hJ3
    -- 4.1. mun:in-subset, from H1, J3
    -- 4.2. instantiate j := k in line 3
    -- 4.3. membership, from 4.1, 4.2
    exact trivial
  -- 5. induction on m starting at 0
  have s5 : ∀ m : ℤ, 0 ≤ m → (∀ p : ℝ → ℝ, Set.MapsTo p D (Set.univ : Set ℝ) → (∀ x ∈ D, p x = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (a k * x ^ k.toNat : ℝ))) → (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ))) < ε)))) := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 5.1. proof
      intro p hK1
      intro hA1
      -- 5.1.1. proof
      have s5_1_1 : ∀ x ∈ D, p x = a 1 * x + a 0 := by
        intro x hK2
        -- 5.1.1.1. mun:in-subset, from H1, K2
        -- 5.1.1.2. instantiate x := x in A1, from K2
        have s5_1_1_2 : p x = (∑ k ∈ Finset.Icc (0 : ℤ) (0 + 1 : ℤ), (a k * x ^ k.toNat : ℝ)) := by exact (hA1 x hK2)
        -- 5.1.1.3. instantiate N := 0, x := x in line 4, from K2
        -- 5.1.1.4. instantiate N := 0 + 1, x := x in line 4, from K2
        -- 5.1.1.5. mun:sum-single a := 0, from 5.1.1.3
        have s5_1_1_5 : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a k * x ^ k.toNat : ℝ)) = a 0 * x ^ 0 := by
          have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a b * x ^ b.toNat : ℝ)) = a 0 * x ^ 0 := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => a k * x ^ k.toNat)) (a := (0 : ℤ))))
          exact hI
        -- 5.1.1.6. calculation
        calc p x = (∑ k ∈ Finset.Icc (0 : ℤ) (0 + 1 : ℤ), (a k * x ^ k.toNat : ℝ)) := s5_1_1_2
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a k * x ^ k.toNat : ℝ)) + a (0 + 1) * x ^ (0 + 1) := by
              have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 + 1 : ℤ), (a b * x ^ b.toNat : ℝ)) = (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a b * x ^ b.toNat : ℝ)) + a (0 + 1) * x ^ (0 + 1) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => a k * x ^ k.toNat)) (n := (0 : ℤ)) (by norm_num)))
              exact hI
          _ = a 0 * x ^ 0 + a (0 + 1) * x ^ (0 + 1) := congrArg (fun t : ℝ => t + a (0 + 1) * x ^ (0 + 1)) s5_1_1_5
          _ = a 1 * x + a 0 := by
              refine (show a 0 * x ^ 0 + a (0 + 1) * x ^ (0 + 1) = a 1 * x + a 0 ↔ a 0 * x ^ 0 + a 1 * x = a 1 * x + a 0 by simp only [zero_add, pow_one]).mpr ?_
              ring1
      -- 5.1.2. thm:derivative-linear h := p, m := a(1), b := a(0), from H1, H7, H8, 5.1.1
      have s5_1_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - a 1) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLinear.derivative_linear (D := D) hH1 (h := p) (Set.mapsTo_univ _ _) (m := a 1) (b := a 0) (c := c) (r := r) hH7 hH8 s5_1_1)
      -- 5.1.3. calculation
      have s5_1_3 : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) = a 1 := by
        calc (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) = (0 + 1) * a (0 + 1) * c ^ 0 := by
              have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (((b : ℝ) + 1) * a (b + 1) * c ^ b.toNat : ℝ)) = (0 + 1) * a (0 + 1) * c ^ 0 := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => ((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat)) (a := (0 : ℤ)))); push_cast at hyp ⊢; exact hyp)
              exact hI
          _ = a 1 := by
              refine (show (0 + 1) * a (0 + 1) * c ^ 0 = a 1 ↔ a 1 * c ^ 0 = a 1 by simp only [zero_add, one_mul]).mpr ?_
              ring1
      -- 5.1.4. substitute Σ(k = 0 to 0) (k + 1)·a(k + 1)·c^k = a(1) (line 5.1.3) into line 5.1.2
      exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - t) < ε)))) s5_1_3.symm s5_1_2
    | succ m hK3 hIH =>
      intro p hK4
      intro hA2
      set! s : ℝ → ℝ := fun t : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (a k * t ^ k.toNat : ℝ) with hD6
      -- 5.2. D6
      have s5_2 : ∀ x ∈ D, s x = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (a k * x ^ k.toNat : ℝ)) := by simp (disch := omega) only [hD6, implies_true]
      -- 5.3. proof
      have s5_3 : ∀ x ∈ D, True := by
        intro x hK5
        -- 5.3.1. mun:in-subset, from H1, K5
        -- 5.3.2. membership, from D6, K5, 5.3.1
        exact trivial
      -- 5.4. mun:function-into, from 5.3
      have s5_4 : Set.MapsTo s D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := s) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
      -- 5.5. instantiate p := s in IH, from 5.2, 5.4
      have s5_5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((s x - s c) / (x - c) - (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ))) < ε)) := by exact (hIH s (Set.mapsTo_univ _ _) s5_2)
      set! e : ℝ → ℝ := fun t : ℝ => a (m + 1 + 1) with hD7
      -- 5.6. D7
      have s5_6 : ∀ x ∈ D, e x = a (m + 1 + 1) := by simp (disch := omega) only [hD7, implies_true]
      -- 5.7. proof
      have s5_7 : ∀ x ∈ D, True := by
        intro x hK6
        -- 5.7.1. membership, from D7, H2, K6
        exact trivial
      -- 5.8. mun:function-into, from 5.7
      have s5_8 : Set.MapsTo e D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := e) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
      -- 5.9. thm:derivative-constant h := e, C := a((m + 1) + 1), from H1, H2, H7, H8, 5.6, 5.8
      have s5_9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((e x - e c) / (x - c) - 0) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeConstant.derivative_constant (D := D) hH1 (h := e) (Set.mapsTo_univ _ _) (C := a (m + 1 + 1)) (c := c) (r := r) hH7 hH8 s5_6)
      set! w : ℝ → ℝ := fun t : ℝ => t ^ (m + 1 + 1).toNat with hD8
      -- 5.10. D8
      have s5_10 : ∀ x ∈ D, w x = x ^ (m + 1 + 1).toNat := by simp (disch := omega) only [hD8, implies_true]
      -- 5.11. proof
      have s5_11 : ∀ x ∈ D, True := by
        intro x hK7
        -- 5.11.1. mun:in-subset, from H1, K7
        -- 5.11.2. membership, from D8, K7, 5.11.1
        exact trivial
      -- 5.12. mun:function-into, from 5.11
      have s5_12 : Set.MapsTo w D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := w) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
      -- 5.13. mun:nat0-successor k := m + 1
      have s5_13 : 0 < m + 1 + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := m + 1) (add_nonneg (hK3) (by norm_num)))
      -- 5.14. algebra
      have s5_14 : m + 1 + 1 - 1 = m + 1 := by ring1
      -- 5.15. mun:nat-minus-one n := (m + 1) + 1, from 5.13
      have s5_15 : 0 ≤ m + 1 + 1 - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := m + 1 + 1) s5_13)
      -- 5.16. thm:derivative-power h := w, n := (m + 1) + 1, from H1, H7, H8, 5.10, 5.12, 5.13
      have r2170_1 : 0 ≤ m + 1 + 1 - 1 := by exact s5_15
      have s5_16 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((w x - w c) / (x - c) - ((m : ℝ) + 1 + 1) * c ^ (m + 1 + 1 - 1)) < ε)) := by (have hyp := (Parley.Stdlib.Derivatives.DerivativePower.derivative_power (D := D) hH1 (h := w) (Set.mapsTo_univ _ _) (n := m + 1 + 1) s5_13 (c := c) (r := r) hH7 hH8 s5_10); simp only [parley_zpow_toNat (n := m + 1 + 1 - 1) (h := r2170_1)] at hyp ⊢; exact_mod_cast hyp)
      -- 5.17. substitute ((m + 1) + 1) − 1 = m + 1 (line 5.14) into line 5.16
      have s5_17 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((w x - w c) / (x - c) - ((m : ℝ) + 1 + 1) * c ^ (m + 1).toNat) < ε)) := by (have hyp := Eq.subst (motive := (fun t : ℤ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((w x - w c) / (x - c) - ((m : ℝ) + 1 + 1) * c ^ t) < ε)))) s5_14 s5_16; simp only [parley_zpow_toNat (n := m + 1) (h := add_nonneg (hK3) (by norm_num))] at hyp ⊢; exact_mod_cast hyp)
      set! q : ℝ → ℝ := fun t : ℝ => a (m + 1 + 1) * t ^ (m + 1 + 1).toNat with hD9
      -- 5.18. proof
      have s5_18 : ∀ x ∈ D, q x = e x * w x := by
        intro x hK8
        -- 5.18.1. D9, from K8
        have s5_18_1 : q x = a (m + 1 + 1) * x ^ (m + 1 + 1).toNat := by simp (disch := omega) only [hD9]
        -- 5.18.2. instantiate x := x in line 5.6, from K8
        have s5_18_2 : e x = a (m + 1 + 1) := by exact (s5_6 x hK8)
        -- 5.18.3. instantiate x := x in line 5.10, from K8
        have s5_18_3 : w x = x ^ (m + 1 + 1).toNat := by exact (s5_10 x hK8)
        -- 5.18.4. calculation
        calc q x = a (m + 1 + 1) * x ^ (m + 1 + 1).toNat := s5_18_1
          _ = e x * x ^ (m + 1 + 1).toNat := congrArg (fun t : ℝ => t * x ^ (m + 1 + 1).toNat) s5_18_2.symm
          _ = e x * w x := congrArg (fun t : ℝ => e x * t) s5_18_3.symm
      -- 5.19. proof
      have s5_19 : ∀ x ∈ D, True := by
        intro x hK9
        -- 5.19.1. mun:in-subset, from H1, K9
        -- 5.19.2. membership, from D9, H2, K9, 5.19.1
        exact trivial
      -- 5.20. mun:function-into, from 5.19
      have s5_20 : Set.MapsTo q D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := q) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
      -- 5.21. thm:derivative-product-by-rule f := e, g := w, h := q, L := 0, M := ((m + 1) + 1)·c^(m + 1), from H1, 5.8, 5.9, 5.12, 5.17, 5.18, 5.20
      have r2213_1 : c ∈ D := by exact s2
      have s5_21 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((q x - q c) / (x - c) - (0 * w c + e c * (((m : ℝ) + 1 + 1) * c ^ (m + 1).toNat))) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeProductByRule.derivative_product_by_rule (D := D) hH1 (f := e) (Set.mapsTo_univ _ _) (g := w) (Set.mapsTo_univ _ _) (h := q) (Set.mapsTo_univ _ _) (c := c) (L := (0 : ℝ)) (M := ((m : ℝ) + 1 + 1) * c ^ (m + 1).toNat) s5_18 s5_9 s5_17)
      -- 5.22. proof
      have s5_22 : ∀ x ∈ D, p x = s x + q x := by
        intro x hK10
        -- 5.22.1. instantiate x := x in A2, from K10
        have s5_22_1 : p x = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1 + 1), (a k * x ^ k.toNat : ℝ)) := by exact (hA2 x hK10)
        -- 5.22.2. instantiate x := x in line 5.2, from K10
        have s5_22_2 : s x = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (a k * x ^ k.toNat : ℝ)) := by exact (s5_2 x hK10)
        -- 5.22.3. D9, from K10
        have s5_22_3 : q x = a (m + 1 + 1) * x ^ (m + 1 + 1).toNat := by simp (disch := omega) only [hD9]
        -- 5.22.4. instantiate N := (m + 1) + 1, x := x in line 4, from K10
        -- 5.22.5. calculation
        calc p x = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1 + 1), (a k * x ^ k.toNat : ℝ)) := s5_22_1
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (a k * x ^ k.toNat : ℝ)) + a (m + 1 + 1) * x ^ (m + 1 + 1).toNat := by exact (Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => a k * x ^ k.toNat)) (n := m + 1) (add_nonneg (hK3) (by norm_num)))
          _ = s x + a (m + 1 + 1) * x ^ (m + 1 + 1).toNat := congrArg (fun t : ℝ => t + a (m + 1 + 1) * x ^ (m + 1 + 1).toNat) s5_22_2.symm
          _ = s x + q x := congrArg (fun t : ℝ => s x + t) s5_22_3.symm
      -- 5.23. thm:derivative-sum-by-rule f := s, g := q, h := p, from H1, 5.4, 5.5, 5.20, 5.21, 5.22
      have r2240_1 : c ∈ D := by exact s2
      have s5_23 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - ((∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) + (0 * w c + e c * (((m : ℝ) + 1 + 1) * c ^ (m + 1).toNat)))) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeSumByRule.derivative_sum_by_rule (D := D) hH1 (f := s) (Set.mapsTo_univ _ _) (g := q) (Set.mapsTo_univ _ _) (h := p) (Set.mapsTo_univ _ _) (c := c) (L := ∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) (M := 0 * w c + e c * (((m : ℝ) + 1 + 1) * c ^ (m + 1).toNat)) s5_22 s5_5 s5_21)
      -- 5.24. instantiate x := c in line 5.6, from 2
      have s5_24 : e c = a (m + 1 + 1) := by exact (s5_6 c s2)
      -- 5.25. mun:sum-last n := m
      have s5_25 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) + ((m : ℝ) + 1 + 1) * a (m + 1 + 1) * c ^ (m + 1).toNat := by
        have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (m + 1), (((b : ℝ) + 1) * a (b + 1) * c ^ b.toNat : ℝ)) = (∑ b ∈ Finset.Icc (0 : ℤ) m, (((b : ℝ) + 1) * a (b + 1) * c ^ b.toNat : ℝ)) + ((m : ℝ) + 1 + 1) * a (m + 1 + 1) * c ^ (m + 1).toNat := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => ((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat)) (n := m) hK3)); push_cast at hyp ⊢; exact hyp)
        exact hI
      -- 5.26. calculation
      have r2251_1 : c ∈ D := by exact s2
      have s5_26 : (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) + (0 * w c + e c * (((m : ℝ) + 1 + 1) * c ^ (m + 1).toNat)) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) := by
        calc (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) + (0 * w c + e c * (((m : ℝ) + 1 + 1) * c ^ (m + 1).toNat)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) + (0 * w c + a (m + 1 + 1) * (((m : ℝ) + 1 + 1) * c ^ (m + 1).toNat)) := congrArg (fun t : ℝ => (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) + (0 * w c + t * (((m : ℝ) + 1 + 1) * c ^ (m + 1).toNat))) s5_24
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) + ((m : ℝ) + 1 + 1) * a (m + 1 + 1) * c ^ (m + 1).toNat := by ring1
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ)) := s5_25.symm
      -- 5.27. substitute Σ(k = 0 to m) (k + 1)·a(k + 1)·c^k + (0·w(c) + e(c)·(((m + 1) + 1)·c^(m + 1))) = Σ(k = 0 to m + 1) (k + 1)·a(k + 1)·c^k (line 5.26) into line 5.23
      exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((p x - p c) / (x - c) - t) < ε)))) s5_26 s5_23
  -- 6. instantiate m := n, p := h in line 5, from H4, H9
  exact (s5 n hH3 h (Set.mapsTo_univ _ _) hH9)

end Parley.Stdlib.Derivatives.DerivativeFiniteSum
