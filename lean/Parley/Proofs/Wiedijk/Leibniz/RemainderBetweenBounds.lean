module

public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Parley.Proofs.Wiedijk.Leibniz.IntegralOfADerivative
public import Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous
public import Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero
public import Parley.Stdlib.Continuity.ContinuousConstant
public import Parley.Stdlib.Continuity.ContinuousPower
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Derivatives.DerivativeConstant
public import Parley.Stdlib.Derivatives.DerivativePower
public import Parley.Stdlib.Integrals.IntegralOrder

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.RemainderBetweenBounds

lemma remainder_between_bounds (m : ℤ) (hH1 : 0 ≤ m) (F : ℝ → ℝ) (hH3 : F 0 = 0) (hH4 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - x ^ m.toNat / (1 + x ^ 2)) < ε))) :
    0 ≤ F 1 ∧ F 1 ≤ 1 / ((m : ℝ) + 1) := by
  have r457_1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by intro x; (exact (Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero.one_plus_square_not_zero (x := x)))
  -- 1. lem:one-plus-square-not-zero
  have s1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by intro x; (exact (Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero.one_plus_square_not_zero (x := x)))
  have r464_1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by exact s1
  set! g : ℝ → ℝ := fun x : ℝ => x ^ m.toNat / (1 + x ^ 2) with hD1
  set! p : ℝ → ℝ := fun x : ℝ => x ^ m.toNat with hD2
  set! z : ℝ → ℝ := fun x : ℝ => (0 : ℝ) with hD3
  have hD4_kind : 0 < m + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := m) hH1)
  set! q : ℤ := m + 1 with hD4
  have hD4_pos := hD4_kind
  set! w : ℝ → ℝ := fun x : ℝ => x ^ q.toNat with hD5
  set! P : ℝ → ℝ := fun x : ℝ => 1 / (q : ℝ) * w x - 0 * z x with hD6
  -- 2. mun:subset-self X := ℝ
  have s2 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 3. mun:interval-real
  have s3 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := (1 : ℝ)))
  -- 4. D1
  have r490_1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by exact s1
  have s4 : ∀ x : ℝ, g x = x ^ m.toNat / (1 + x ^ 2) := by simp (disch := omega) only [hD1, implies_true]
  -- 5. membership, from D1
  have r494_1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by exact s1
  -- 6. mun:function-into, from 5
  -- 7. lem:integrand-continuous, from 4, 6
  have s7 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous.integrand_continuous (m := m) hH1 (g := g) s4)
  -- 8. proof
  have s8 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - g x) < ε)) := by
    intro x
    -- 8.1. instantiate x := x in H4
    have r509_1 : 1 + x ^ 2 ≠ 0 := by exact (s1 x)
    have s8_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - x ^ m.toNat / (1 + x ^ 2)) < ε)) := by exact (hH4 x)
    -- 8.2. substitute g(x) = x^m/(1 + x²) (line 4) into line 8.1
    exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - t) < ε)))) (s4 x).symm s8_1
  -- 9. lem:integral-of-a-derivative f := g, from 6, 7, 8
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → ((x 0 = 0 ∧ x n = 1) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - (F 1 - F 0)) < ε)))) := by exact (Parley.Proofs.Wiedijk.Leibniz.IntegralOfADerivative.integral_of_a_derivative (f := g) s7 (F := F) s8)
  -- 10. thm:continuous-power D := ℝ, n := m, from D2, 2
  have s10 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (p x - p c) < ε))) := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    (have hyp := (by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Continuity.ContinuousPower.continuous_power (D := (Set.univ : Set ℝ)) s2 (n := m) hH1)); push_cast at hyp; exact hyp)
  -- 11. thm:continuous-constant D := ℝ, C := 0, from D3, 2
  have s11 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (z x - z c) < ε))) := by
    simp only [hD3] at ⊢
    push_cast at ⊢
    (have hyp := (by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Continuity.ContinuousConstant.continuous_constant (D := (Set.univ : Set ℝ)) s2 (C := (0 : ℝ)))); push_cast at hyp; exact hyp)
  -- 12. D3
  have s12 : ∀ x : ℝ, z x = 0 := by simp (disch := omega) only [hD3, implies_true]
  -- 13. membership, from D3
  -- 14. instantiate x := 0 in line 12
  have s14 : z 0 = 0 := by exact (s12 (0 : ℝ))
  -- 15. instantiate x := 1 in line 12
  have s15 : z 1 = 0 := by exact (s12 (1 : ℝ))
  -- 16. D5
  have s16 : ∀ x : ℝ, w x = x ^ q.toNat := by simp (disch := omega) only [hD5, implies_true]
  -- 17. D6
  have s17 : ∀ x : ℝ, P x = 1 / (q : ℝ) * w x - 0 * z x := by simp (disch := omega) only [hD6, implies_true]
  -- 18. membership, from D5, D6
  -- 19. mun:function-into, from 18
  -- 20. proof
  have s20 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((z a - z x) / (a - x) - z x) < ε)) := by
    intro x
    -- 20.1. mun:open-interval-real a := x − 1, b := x + 1
    have s20_1 : (Set.Ioo (x - 1) (x + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := x - 1) (b := x + 1))
    -- 20.2. thm:derivative-constant D := ℝ, h := z, C := 0, c := x, r := 1, from 2, 12, 20.1
    have s20_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((z a - z x) / (a - x) - 0) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeConstant.derivative_constant (D := (Set.univ : Set ℝ)) s2 (h := z) (Set.mapsTo_univ _ _) (C := (0 : ℝ)) (c := x) (r := (1 : ℝ)) (by norm_num) s20_1 (by simpa only [Set.mem_univ, forall_const] using s12))
    -- 20.3. instantiate x := x in line 12
    have s20_3 : z x = 0 := by exact (s12 x)
    -- 20.4. substitute z(x) = 0 (line 20.3) into line 20.2
    exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((z a - z x) / (a - x) - t) < ε)))) s20_3.symm s20_2
  -- 21. proof
  have s21 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((P a - P x) / (a - x) - p x) < ε)) := by
    intro x
    -- 21.1. mun:open-interval-real a := x − 1, b := x + 1
    have s21_1 : (Set.Ioo (x - 1) (x + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := x - 1) (b := x + 1))
    -- 21.2. thm:derivative-power D := ℝ, h := w, n := q, c := x, r := 1, from 2, 16, 21.1
    have r574_1 : 0 ≤ q - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := q) hD4_pos)
    have s21_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((w a - w x) / (a - x) - (q : ℝ) * x ^ (q - 1)) < ε)) := by (have hyp := (Parley.Stdlib.Derivatives.DerivativePower.derivative_power (D := (Set.univ : Set ℝ)) s2 (h := w) (Set.mapsTo_univ _ _) (n := q) hD4_pos (c := x) (r := (1 : ℝ)) (by norm_num) s21_1 (by simpa only [Set.mem_univ, forall_const] using s16)); simp only [parley_zpow_toNat (n := q - 1) (h := r574_1)] at hyp ⊢; exact_mod_cast hyp)
    -- 21.3. mun:derivative-combination D := ℝ, f := w, g := z, h := P, c := x, p := 1/q, q := 0, from 2, 17, 19, 20, 21.2
    have r578_1 : 0 ≤ q - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := q) hD4_pos)
    have s21_3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((P a - P x) / (a - x) - (1 / (q : ℝ) * ((q : ℝ) * x ^ (q - 1)) - 0 * z x)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := (Set.univ : Set ℝ)) s2 (f := w) (Set.mapsTo_univ _ _) (g := z) (Set.mapsTo_univ _ _) (h := P) (Set.mapsTo_univ _ _) (c := x) (Set.mem_univ _) (p := 1 / (q : ℝ)) (q := (0 : ℝ)) (L := (q : ℝ) * x ^ (q - 1)) (M := z x) (by simpa only [Set.mem_univ, forall_const] using s17) s21_2 (s20 x))
    -- 21.4. algebra, from D4
    have s21_4 : q - 1 = m := by
      simp only [hD4] at ⊢
      ring1
    -- 21.5. calculation
    have r586_1 : 0 ≤ q - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := q) hD4_pos)
    have s21_5 : 1 / (q : ℝ) * ((q : ℝ) * x ^ (q - 1)) - 0 * z x = p x := by
      calc 1 / (q : ℝ) * ((q : ℝ) * x ^ (q - 1)) - 0 * z x = 1 / (q : ℝ) * ((q : ℝ) * x ^ m.toNat) - 0 * z x := by (have hyp := congrArg (fun t : ℤ => 1 / (q : ℝ) * ((q : ℝ) * x ^ t) - 0 * z x) s21_4; simp only [parley_zpow_toNat (n := q - 1) (h := r586_1), parley_zpow_toNat (n := m) (h := hH1)] at hyp ⊢; exact_mod_cast hyp)
        _ = x ^ m.toNat := by have hz1 : (q : ℝ) ≠ 0 := (by positivity); field
        _ = p x := by simp (disch := omega) only [hD2]
    -- 21.6. substitute 1/q·(q·x^(q − 1)) − 0·z(x) = p(x) (line 21.5) into line 21.3
    exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((P a - P x) / (a - x) - t) < ε)))) s21_5 s21_3
  -- 22. lem:integral-of-a-derivative f := p, F := P, from 10, 19, 21
  have s22 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → ((x 0 = 0 ∧ x n = 1) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (p (t k) * (x k - x (k - 1)) : ℝ)) - (P 1 - P 0)) < ε)))) := by exact (Parley.Proofs.Wiedijk.Leibniz.IntegralOfADerivative.integral_of_a_derivative (f := p) s10 (F := P) s21)
  -- 23. lem:integral-of-a-derivative f := z, F := z, from 11, 20
  have s23 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → ((x 0 = 0 ∧ x n = 1) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (z (t k) * (x k - x (k - 1)) : ℝ)) - (z 1 - z 0)) < ε)))) := by exact (Parley.Proofs.Wiedijk.Leibniz.IntegralOfADerivative.integral_of_a_derivative (f := z) s11 (F := z) s20)
  -- 24. proof
  have s24 : ∀ u ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), z u ≤ g u := by
    intro u hK4
    -- 24.1. def:interval x := u, from K4
    have s24_1 : (True ∧ 0 ≤ u) ∧ u ≤ 1 := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := (0 : ℝ)) (b := (1 : ℝ)))).mp hK4).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := (0 : ℝ)) (b := (1 : ℝ)))).mp hK4).2⟩
    -- 24.2. mun:power-nonneg a := u, from 24.1
    have s24_2 : u ^ m.toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := u) (m := m) hH1 s24_1.1.2)
    -- 24.3. mun:square-nonneg x := u
    have s24_3 : u ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := u))
    -- 24.4. mun:quotient-nonneg x := u^m, y := 1 + u², from 24.2
    have r616_1 : 1 + u ^ 2 > 0 := by linarith only [s24_3]
    have s24_4 : u ^ m.toNat / (1 + u ^ 2) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := u ^ m.toNat) (y := 1 + u ^ 2) s24_2 r616_1)
    -- 24.5. calculation
    calc z u = 0 := by exact (s12 u)
      _ ≤ u ^ m.toNat / (1 + u ^ 2) := s24_4
      _ = g u := by simp (disch := omega) only [hD1]
  -- 25. proof
  have s25 : ∀ u ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), g u ≤ p u := by
    intro u hK5
    -- 25.1. def:interval x := u, from K5
    have s25_1 : (True ∧ 0 ≤ u) ∧ u ≤ 1 := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := (0 : ℝ)) (b := (1 : ℝ)))).mp hK5).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := (0 : ℝ)) (b := (1 : ℝ)))).mp hK5).2⟩
    -- 25.2. mun:power-nonneg a := u, from 25.1
    have s25_2 : u ^ m.toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := u) (m := m) hH1 s25_1.1.2)
    -- 25.3. mun:square-nonneg x := u
    have s25_3 : u ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := u))
    -- 25.4. inequalities, from 25.3
    have s25_4 : 1 ≤ 1 + u ^ 2 := by linarith only [s25_3]
    -- 25.5. mun:reciprocal-order x := 1, y := 1 + u², from 25.4
    have r642_1 : 1 + u ^ 2 > 0 := by linarith only [s25_3]
    have s25_5 : 1 / (1 + u ^ 2) ≤ 1 / 1 := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (1 : ℝ)) (by norm_num) (y := 1 + u ^ 2) r642_1)).mp s25_4
    -- 25.6. mun:multiply-le-nonneg x := 1/(1 + u²), y := 1/1, c := u^m, from 25.2, 25.5
    have r646_1 : 1 + u ^ 2 ≠ 0 := s1 u
    have s25_6 : 1 / (1 + u ^ 2) * u ^ m.toNat ≤ 1 / 1 * u ^ m.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := 1 / (1 + u ^ 2)) (y := (1 / 1 : ℝ)) (c := u ^ m.toNat) s25_5 s25_2)
    -- 25.7. calculation
    have r650_1 : 1 + u ^ 2 ≠ 0 := s1 u
    calc g u = u ^ m.toNat / (1 + u ^ 2) := by simp (disch := omega) only [hD1]
      _ = 1 / (1 + u ^ 2) * u ^ m.toNat := by have hz1 : 1 + u ^ 2 ≠ 0 := r650_1; field
      _ ≤ 1 / 1 * u ^ m.toNat := s25_6
      _ = u ^ m.toNat := by
          refine (show 1 / 1 * u ^ m.toNat = u ^ m.toNat ↔ u ^ m.toNat = u ^ m.toNat by simp only [div_one, one_mul]).mpr ?_
          ring1
      _ = p u := by simp (disch := omega) only [hD2]
  -- 26. algebra, from 14, 15
  have s26 : z 1 - z 0 = 0 := by linear_combination (-1) * s14 + s15
  -- 27. thm:integral-order a := 0, b := 1, D := ℝ, E := ℝ, f := z, I := z(1) − z(0), J := F(1) − F(0), from 2, 3, 6, 9, 23, 24
  have s27 : z 1 - z 0 ≤ F 1 - F 0 := by exact (Parley.Stdlib.Integrals.IntegralOrder.integral_order (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) (D := (Set.univ : Set ℝ)) s2 (E := (Set.univ : Set ℝ)) s2 s3 s3 (f := z) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) s24 (I := z 1 - z 0) (J := F 1 - F 0) s23 s9)
  -- 28. thm:integral-order a := 0, b := 1, D := ℝ, E := ℝ, f := g, g := p, I := F(1) − F(0), J := P(1) − P(0), from 2, 3, 6, 9, 22, 25
  have s28 : F 1 - F 0 ≤ P 1 - P 0 := by exact (Parley.Stdlib.Integrals.IntegralOrder.integral_order (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) (D := (Set.univ : Set ℝ)) s2 (E := (Set.univ : Set ℝ)) s2 s3 s3 (f := g) (Set.mapsTo_univ _ _) (g := p) (Set.mapsTo_univ _ _) s25 (I := F 1 - F 0) (J := P 1 - P 0) s9 s22)
  -- 29. mun:zero-power n := q
  have s29 : (0 ^ q.toNat : ℤ) = 0 := by exact (Parley.Items.Stdlib.Numbers.mun_zero_power (n := q) hD4_pos)
  -- 30. mun:one-power m := q
  have s30 : (1 ^ q.toNat : ℤ) = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_one_power (m := q)); simp only [parley_zpow_toNat (n := q) (h := le_of_lt hD4_pos)] at hyp ⊢; exact_mod_cast hyp)
  -- 31. calculation
  have s31 : P 1 - P 0 = 1 / ((m : ℝ) + 1) := by
    calc P 1 - P 0 = 1 / (q : ℝ) * 1 ^ q.toNat - 0 * 0 - (1 / (q : ℝ) * 0 ^ q.toNat - 0 * 0) := by simp only [hD3, hD5, hD6] at ⊢
      _ = 1 / (q : ℝ) * 1 - 0 * 0 - (1 / (q : ℝ) * 0 ^ q.toNat - 0 * 0) := by
          have e_w : (1 ^ q.toNat : ℝ) = 1 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s30; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℝ => 1 / (q : ℝ) * t - 0 * 0 - (1 / (q : ℝ) * 0 ^ q.toNat - 0 * 0)) e_w
      _ = 1 / (q : ℝ) * 1 - 0 * 0 - (1 / (q : ℝ) * 0 - 0 * 0) := by
          have e_w : (0 ^ q.toNat : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s29; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℝ => 1 / (q : ℝ) * 1 - 0 * 0 - (1 / (q : ℝ) * t - 0 * 0)) e_w
      _ = 1 / ((m : ℝ) + 1) := by
          simp only [hD4] at s29 s30 ⊢
          push_cast at s29 s30 ⊢
          have hz1 : (m : ℝ) + 1 ≠ 0 := (by exact_mod_cast hD4_pos.ne'); field
  -- 32. calculation
  have s32 : F 1 - F 0 = F 1 := by
    calc F 1 - F 0 = F 1 - 0 := congrArg (fun t : ℝ => F 1 - t) hH3
      _ = F 1 := by
          refine (show F 1 - 0 = F 1 ↔ F 1 = F 1 by simp only [sub_zero]).mpr ?_
          ring1
  -- 33. substitute
  have s33 : 0 ≤ F 1 := by
    have c1 : z 1 - z 0 = 0 := congrArg (fun t : ℝ => t) s26
    have row1 : 0 ≤ F 1 - F 0 := Eq.subst (motive := (fun t : ℝ => t ≤ F 1 - F 0)) c1 s27
    have c2 : F 1 - F 0 = F 1 := congrArg (fun t : ℝ => t) s32
    have row2 : 0 ≤ F 1 := Eq.subst (motive := (fun t : ℝ => 0 ≤ t)) c2 row1
    exact row2
  -- 34. substitute
  have r697_1 : 0 < m + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := m) hH1)
  have s34 : F 1 ≤ 1 / ((m : ℝ) + 1) := by
    have c1 : P 1 - P 0 = 1 / ((m : ℝ) + 1) := congrArg (fun t : ℝ => t) s31
    have row1 : F 1 - F 0 ≤ 1 / ((m : ℝ) + 1) := Eq.subst (motive := (fun t : ℝ => F 1 - F 0 ≤ t)) c1 s28
    have c2 : F 1 - F 0 = F 1 := congrArg (fun t : ℝ => t) s32
    have row2 : F 1 ≤ 1 / ((m : ℝ) + 1) := Eq.subst (motive := (fun t : ℝ => t ≤ 1 / ((m : ℝ) + 1))) c2 row1
    exact row2
  -- 35. join 33, 34
  have s35a : 0 ≤ F 1 := s33
  have s35b : F 1 ≤ 1 / ((m : ℝ) + 1) := s34
  exact ⟨s35a, s35b⟩

end Parley.Proofs.Wiedijk.Leibniz.RemainderBetweenBounds
