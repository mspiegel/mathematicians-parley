module

public import Functions
public import PowerTactics
public import Batteries.Classes.RatCast
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero
public import Parley.Proofs.Wiedijk.Leibniz.RemainderAfterOneTerm
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Derivatives.DerivativePower

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.RemainderFunctions

lemma remainder_functions (t : ℤ → ℚ) (hD1 : ∀ k : ℤ, 0 ≤ k → t k = (-1) ^ k.toNat / (2 * (k : ℚ) + 1)) (g : ℤ → ℝ → ℝ) (hD2 : ∀ n : ℤ, 0 ≤ n → (∀ x : ℝ, g n x = x ^ (2 * n).toNat / (1 + x ^ 2))) :
    (∀ n : ℤ, 0 ≤ n → (∃ F : ℝ → ℝ, Set.MapsTo F (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((F 0 = 0 ∧ Real.pi / 4 - (∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ)) = (-1) ^ (n + 1).toNat * F 1) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - g (n + 1) x) < ε)))))) := by
  -- 1. membership, from D1
  have r134_1 : ∀ k : ℤ, 0 ≤ k → 0 < 2 * k + 1 := by intro k h_k; (exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * k) (mul_nonneg (by norm_num) (h_k))))
  -- 2. lem:one-plus-square-not-zero
  have s2 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by intro x; (exact (Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero.one_plus_square_not_zero (x := x)))
  set! R : ℝ → ℝ := fun x : ℝ => x - Real.arctan x with hD3
  -- 3. D3
  have s3 : ∀ x : ℝ, R x = x - Real.arctan x := by simp (disch := omega) only [hD3, implies_true]
  -- 4. membership, from D3
  -- 5. mun:function-into, from 4
  -- 6. mun:arctan-values
  have s6a : Real.arctan (0 : ℝ) = 0 := by exact Parley.Items.Stdlib.Trigonometry.mun_arctan_values_1
  have s6b : Real.arctan (1 : ℝ) = Real.pi / 4 := by exact Parley.Items.Stdlib.Trigonometry.mun_arctan_values_2
  -- 7. calculation
  have s7 : R 0 = 0 := by
    calc R 0 = 0 - Real.arctan (0 : ℝ) := by simp (disch := omega) only [hD3]
      _ = 0 - 0 := congrArg (fun u : ℝ => 0 - u) s6a
      _ = 0 := by norm_num
  -- 8. calculation
  have s8 : R 1 = 1 - Real.pi / 4 := by
    calc R 1 = 1 - Real.arctan (1 : ℝ) := by simp (disch := omega) only [hD3]
      _ = 1 - Real.pi / 4 := congrArg (fun u : ℝ => 1 - u) s6b
  -- 9. induction on n starting at 0
  intro n h_n
  replace h_n : 0 ≤ n := by omega
  induction n, h_n using LeanBridges.Functions.le_induction with
  | base =>
    -- 9.1. calculation
    have s9_1 : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (t k : ℚ)) = 1 := by
      calc (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (t k : ℚ)) = t 0 := by exact (Parley.Items.Stdlib.Sums.mun_sum_single (t := t) (a := (0 : ℤ)))
        _ = (-1) ^ 0 / (2 * 0 + 1) := by simp (disch := omega) only [hD1, Int.reduceToNat]; push_cast; norm_num
        _ = 1 := by norm_num
    -- 9.2. calculation
    have s9_2 : Real.pi / 4 - (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((t k : ℝ) : ℝ)) = (-1) ^ (0 + 1) * R 1 := by
      calc Real.pi / 4 - (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((t k : ℝ) : ℝ)) = Real.pi / 4 - 1 := by
            have e_w : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((t k : ℝ) : ℝ)) = 1 := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) s9_1; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun u : ℝ => Real.pi / 4 - u) e_w
        _ = (-1) ^ (0 + 1) * R 1 := by
            refine (show Real.pi / 4 - 1 = (-1) ^ (0 + 1) * R 1 ↔ Real.pi / 4 - 1 = -1 * R 1 by simp only [zero_add, pow_one]).mpr ?_
            linear_combination ((16) / (((4 : ℝ)) * ((4 : ℝ)))) * s8
    -- 9.3. proof
    have s9_3 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((R a - R x) / (a - x) - g (0 + 1) x) < ε)) := by
      intro x
      -- 9.3.1. lem:remainder-after-one-term F := R, c := x, from 3, 5
      have r189_1 : 1 + x ^ 2 ≠ 0 := by exact (s2 x)
      have s9_3_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((R a - R x) / (a - x) - x ^ 2 / (1 + x ^ 2)) < ε)) := by exact (Parley.Proofs.Wiedijk.Leibniz.RemainderAfterOneTerm.remainder_after_one_term (F := R) s3 (c := x))
      -- 9.3.2. calculation
      have r193_1 : 1 + x ^ 2 ≠ 0 := by exact (s2 x)
      have s9_3_2 : g (0 + 1) x = x ^ 2 / (1 + x ^ 2) := by
        calc g (0 + 1) x = x ^ (2 * (0 + 1)) / (1 + x ^ 2) := by simp (disch := omega) only [hD2, Int.reduceAdd, Int.reduceMul, Int.reduceToNat, Nat.reduceAdd, Nat.reduceMul]
          _ = x ^ 2 / (1 + x ^ 2) := by norm_num
      -- 9.3.3. substitute g(0 + 1, x) = x²/(1 + x²) (line 9.3.2) into line 9.3.1
      exact Eq.subst (motive := (fun u : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((R a - R x) / (a - x) - u) < ε)))) s9_3_2.symm s9_3_1
    -- 9.4. exhibit, from 5, 7, 9.2, 9.3
    exact ⟨R, Set.mapsTo_univ _ _, ⟨⟨s7, s9_2⟩, s9_3⟩⟩
  | succ n hK2 hIH =>
    -- 9.5. obtain F from IH
    obtain ⟨F, _, ⟨⟨s9_5a, s9_5b⟩, s9_5c⟩⟩ := hIH
    have hD4_kind : 0 < 2 * (n + 1) + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * (n + 1)) (mul_nonneg (by norm_num) (add_nonneg (hK2) (by norm_num))))
    set! q : ℤ := 2 * (n + 1) + 1 with hD4
    have hD4_pos := hD4_kind
    set! P : ℝ → ℝ := fun x : ℝ => x ^ q.toNat with hD5
    set! G : ℝ → ℝ := fun x : ℝ => 1 / (q : ℝ) * P x - 1 * F x with hD6
    -- 9.6. D5
    have s9_6 : ∀ x : ℝ, P x = x ^ q.toNat := by simp (disch := omega) only [hD5, implies_true]
    -- 9.7. D6
    have s9_7 : ∀ x : ℝ, G x = 1 / (q : ℝ) * P x - 1 * F x := by simp (disch := omega) only [hD6, implies_true]
    -- 9.8. membership, from D5, D6, 9.5
    -- 9.9. mun:function-into, from 9.8
    -- 9.10. mun:subset-self X := ℝ
    have s9_10 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
    -- 9.11. algebra, from D4
    have s9_11 : q - 1 = 2 * (n + 1) := by
      simp only [hD4] at ⊢
      ring1
    -- 9.12. algebra
    have s9_12 : 2 * (n + 1 + 1) = 2 * (n + 1) + 2 := by ring1
    -- 9.13. proof
    have s9_13 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((G a - G x) / (a - x) - g (n + 1 + 1) x) < ε)) := by
      intro x
      -- 9.13.1. mun:open-interval-real a := x − 1, b := x + 1
      have s9_13_1 : (Set.Ioo (x - 1) (x + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := x - 1) (b := x + 1))
      -- 9.13.2. thm:derivative-power D := ℝ, h := P, n := q, c := x, r := 1, from 9.6, 9.10, 9.13.1
      have r251_1 : 0 ≤ q - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := q) hD4_pos)
      have s9_13_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((P a - P x) / (a - x) - (q : ℝ) * x ^ (q - 1)) < ε)) := by (have hyp := (Parley.Stdlib.Derivatives.DerivativePower.derivative_power (D := (Set.univ : Set ℝ)) s9_10 (h := P) (Set.mapsTo_univ _ _) (n := q) hD4_pos (c := x) (r := (1 : ℝ)) (by norm_num) s9_13_1 (by simpa only [Set.mem_univ, forall_const] using s9_6)); simp only [parley_zpow_toNat (n := q - 1) (h := r251_1)] at hyp ⊢; exact_mod_cast hyp)
      -- 9.13.3. substitute q − 1 = 2(n + 1) (line 9.11) into line 9.13.2
      have s9_13_3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((P a - P x) / (a - x) - (q : ℝ) * x ^ (2 * (n + 1)).toNat) < ε)) := by (have hyp := Eq.subst (motive := (fun u : ℤ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((P a - P x) / (a - x) - (q : ℝ) * x ^ u) < ε)))) s9_11 s9_13_2; simp only [parley_zpow_toNat (n := 2 * (n + 1)) (h := mul_nonneg (by norm_num) (add_nonneg (hK2) (by norm_num)))] at hyp ⊢; exact_mod_cast hyp)
      -- 9.13.4. mun:derivative-combination D := ℝ, f := P, g := F, h := G, c := x, p := 1/q, q := 1, from 9.5, 9.7, 9.9, 9.10, 9.13.3
      have s9_13_4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((G a - G x) / (a - x) - (1 / (q : ℝ) * ((q : ℝ) * x ^ (2 * (n + 1)).toNat) - 1 * g (n + 1) x)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s9_10 (f := P) (Set.mapsTo_univ _ _) (g := F) (Set.mapsTo_univ _ _) (h := G) (Set.mapsTo_univ _ _) (c := x) (Set.mem_univ _) (p := 1 / (q : ℝ)) (q := (1 : ℝ)) (L := (q : ℝ) * x ^ (2 * (n + 1)).toNat) (M := g (n + 1) x) (by simpa only [Set.mem_univ, forall_const] using s9_7) s9_13_3 (s9_5c x))
      -- 9.13.5. calculation
      have s9_13_5 : x ^ (2 * (n + 1 + 1)).toNat = x ^ (2 * (n + 1)).toNat * x ^ 2 := by
        calc x ^ (2 * (n + 1 + 1)).toNat = x ^ (2 * (n + 1) + 2).toNat := congrArg (fun u : ℤ => x ^ u.toNat) s9_12
          _ = x ^ (2 * (n + 1)).toNat * x ^ 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := x) (m := 2 * (n + 1)) (mul_nonneg (by norm_num) (add_nonneg (hK2) (by norm_num))) (n := (2 : ℤ)) (by norm_num))
      -- 9.13.6. calculation
      have r267_1 : 1 + x ^ 2 ≠ 0 := by exact (s2 x)
      have s9_13_6 : 1 / (q : ℝ) * ((q : ℝ) * x ^ (2 * (n + 1)).toNat) - 1 * g (n + 1) x = g (n + 1 + 1) x := by
        calc 1 / (q : ℝ) * ((q : ℝ) * x ^ (2 * (n + 1)).toNat) - 1 * g (n + 1) x = 1 / (q : ℝ) * ((q : ℝ) * x ^ (2 * (n + 1)).toNat) - 1 * (x ^ (2 * (n + 1)).toNat / (1 + x ^ 2)) := by simp (disch := omega) only [hD2]
          _ = x ^ (2 * (n + 1)).toNat * x ^ 2 / (1 + x ^ 2) := by
              refine (show 1 / (q : ℝ) * ((q : ℝ) * x ^ (2 * (n + 1)).toNat) - 1 * (x ^ (2 * (n + 1)).toNat / (1 + x ^ 2)) = x ^ (2 * (n + 1)).toNat * x ^ 2 / (1 + x ^ 2) ↔ 1 / (q : ℝ) * ((q : ℝ) * x ^ (2 * (n + 1)).toNat) - x ^ (2 * (n + 1)).toNat / (1 + x ^ 2) = x ^ (2 * (n + 1)).toNat * x ^ 2 / (1 + x ^ 2) by simp only [one_mul]).mpr ?_
              have hz1 : (q : ℝ) ≠ 0 := (by positivity); have hz2 : 1 + x ^ 2 ≠ 0 := r267_1; field
          _ = x ^ (2 * (n + 1 + 1)).toNat / (1 + x ^ 2) := congrArg (fun u : ℝ => u / (1 + x ^ 2)) s9_13_5.symm
          _ = g (n + 1 + 1) x := by simp (disch := omega) only [hD2]
      -- 9.13.7. substitute 1/q·(q·x^(2(n + 1))) − 1·g(n + 1, x) = g((n + 1) + 1, x) (line 9.13.6) into line 9.13.4
      exact Eq.subst (motive := (fun u : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((G a - G x) / (a - x) - u) < ε)))) s9_13_6 s9_13_4
    -- 9.14. mun:zero-power n := q
    have s9_14 : (0 ^ q.toNat : ℤ) = 0 := by exact (Parley.Items.Stdlib.Numbers.mun_zero_power (n := q) hD4_pos)
    -- 9.15. mun:one-power m := q
    have s9_15 : (1 ^ q.toNat : ℤ) = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_one_power (m := q)); simp only [parley_zpow_toNat (n := q) (h := le_of_lt hD4_pos)] at hyp ⊢; exact_mod_cast hyp)
    -- 9.16. calculation
    have s9_16 : G 0 = 0 := by
      calc G 0 = 1 / (q : ℝ) * P 0 - 1 * F 0 := by simp (disch := omega) only [hD6]
        _ = 1 / (q : ℝ) * 0 ^ q.toNat - 1 * F 0 := by simp (disch := omega) only [hD5]
        _ = 1 / (q : ℝ) * 0 - 1 * F 0 := by
            have e_w : (0 ^ q.toNat : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s9_14; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun u : ℝ => 1 / (q : ℝ) * u - 1 * F 0) e_w
        _ = 1 / (q : ℝ) * 0 - 1 * 0 := congrArg (fun u : ℝ => 1 / (q : ℝ) * 0 - 1 * u) s9_5a
        _ = 0 := by
            refine (show 1 / (q : ℝ) * 0 - 1 * 0 = 0 ↔ 1 / (q : ℝ) * 0 = 0 by simp only [one_mul, sub_zero]).mpr ?_
            have hz1 : (q : ℝ) ≠ 0 := (by positivity); field
    -- 9.17. calculation
    have s9_17 : G 1 = 1 / (q : ℝ) - F 1 := by
      calc G 1 = 1 / (q : ℝ) * P 1 - 1 * F 1 := by simp (disch := omega) only [hD6]
        _ = 1 / (q : ℝ) * 1 ^ q.toNat - 1 * F 1 := by simp (disch := omega) only [hD5]
        _ = 1 / (q : ℝ) * 1 - 1 * F 1 := by
            have e_w : (1 ^ q.toNat : ℝ) = 1 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s9_15; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun u : ℝ => 1 / (q : ℝ) * u - 1 * F 1) e_w
        _ = 1 / (q : ℝ) - F 1 := by
            refine (show 1 / (q : ℝ) * 1 - 1 * F 1 = 1 / (q : ℝ) - F 1 ↔ 1 / (q : ℝ) - F 1 = 1 / (q : ℝ) - F 1 by simp only [mul_one, one_mul]).mpr ?_
            have hz1 : (q : ℝ) ≠ 0 := (by positivity); field
    -- 9.18. algebra, from D1, D4
    have s9_18 : t (n + 1) = (-1) ^ (n + 1).toNat / (q : ℚ) := by rw [hD1 (n + 1) (add_nonneg (hK2) (by norm_num))]; simp only [hD4] at ⊢; push_cast at ⊢; rfl
    -- 9.19. calculation
    have s9_19 : (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (t k : ℚ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℚ)) + (-1) ^ (n + 1).toNat / (q : ℚ) := by
      calc (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (t k : ℚ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℚ)) + t (n + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_last (t := t) (n := n) hK2)
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℚ)) + (-1) ^ (n + 1).toNat / (q : ℚ) := congrArg (fun u : ℚ => (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℚ)) + u) s9_18
    -- 9.20. mun:sum-real a := 0, b := n
    -- 9.21. mun:exponent-step a := −1, m := n + 1
    have s9_21 : ((-1) ^ (n + 1 + 1).toNat : ℤ) = (-1) ^ (n + 1).toNat * -1 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (-1 : ℤ)) (m := n + 1) (add_nonneg (hK2) (by norm_num)))
    -- 9.22. calculation
    have s9_22 : Real.pi / 4 - (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((t k : ℝ) : ℝ)) = (-1) ^ (n + 1 + 1).toNat * G 1 := by
      calc Real.pi / 4 - (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((t k : ℝ) : ℝ)) = Real.pi / 4 - ((∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ)) + (-1) ^ (n + 1).toNat / (q : ℝ)) := by
            have e_w : (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((t k : ℝ) : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ)) + (-1) ^ (n + 1).toNat / (q : ℝ) := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) s9_19; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun u : ℝ => Real.pi / 4 - u) e_w
        _ = (-1) ^ (n + 1).toNat * F 1 - (-1) ^ (n + 1).toNat / (q : ℝ) := by have hz1 : (q : ℝ) ≠ 0 := (by positivity); linear_combination (norm := (field)) ((16) / (((4 : ℝ)) * ((4 : ℝ)))) * s9_5b
        _ = (-1) ^ (n + 1).toNat * -1 * (1 / (q : ℝ) - F 1) := by have hz1 : (q : ℝ) ≠ 0 := (by positivity); field
        _ = (-1) ^ (n + 1).toNat * -1 * G 1 := congrArg (fun u : ℝ => (-1) ^ (n + 1).toNat * -1 * u) s9_17.symm
        _ = (-1) ^ (n + 1 + 1).toNat * G 1 := by
            have e_w : ((-1) ^ (n + 1).toNat * -1 : ℝ) = (-1) ^ (n + 1 + 1).toNat := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s9_21.symm; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun u : ℝ => u * G 1) e_w
    -- 9.23. exhibit, from 9.9, 9.13, 9.16, 9.22
    exact ⟨G, Set.mapsTo_univ _ _, ⟨⟨s9_16, s9_22⟩, s9_13⟩⟩

end Parley.Proofs.Wiedijk.Leibniz.RemainderFunctions
