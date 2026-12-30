module

public import PowerTactics
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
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
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativePower
public import Parley.Stdlib.Derivatives.DerivativeProductByRule
public import Parley.Stdlib.Exponential.DerivativeExpMultiple

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.PowerTimesExp

lemma power_times_exp (m : ℤ) (hH1 : 0 ≤ m) (h : ℝ → ℝ) (hH3 : ∀ x : ℝ, h x = x ^ (m + 1).toNat * Real.exp (-x)) (c : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - (((m : ℝ) + 1) * c ^ m.toNat * Real.exp (-c) - c ^ (m + 1).toNat * Real.exp (-c))) < ε))) := by
  -- 1. mun:subset-self X := ℝ
  have s1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 2. mun:open-interval-real a := c − 1, b := c + 1
  have s2 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := c - 1) (b := c + 1))
  set! P : ℝ → ℝ := fun x : ℝ => x ^ (m + 1).toNat with hD3
  set! E : ℝ → ℝ := fun x : ℝ => Real.exp (-1 * x) with hD4
  -- 3. D3
  have s3 : ∀ x : ℝ, P x = x ^ (m + 1).toNat := by simp (disch := omega) only [hD3, implies_true]
  -- 4. D4
  have s4 : ∀ x : ℝ, E x = Real.exp (-1 * x) := by simp (disch := omega) only [hD4, implies_true]
  -- 5. mun:nat0-successor k := m
  have s5 : 0 < m + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := m) hH1)
  -- 6. thm:derivative-power D := ℝ, h := P, n := m + 1, r := 1, from 1, 2, 3, 5
  have r431_1 : 0 ≤ m + 1 - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := m + 1) s5)
  have s6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((P x - P c) / (x - c) - ((m : ℝ) + 1) * c ^ (m + 1 - 1)) < ε)) := by (have hyp := (Parley.Stdlib.Derivatives.DerivativePower.derivative_power (D := (Set.univ : Set ℝ)) s1 (h := P) (Set.mapsTo_univ _ _) (n := m + 1) s5 (c := c) (r := (1 : ℝ)) (by norm_num) s2 (by simpa only [Set.mem_univ, forall_const] using s3)); simp only [parley_zpow_toNat (n := m + 1 - 1) (h := r431_1)] at hyp ⊢; exact_mod_cast hyp)
  -- 7. substitute
  have s7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((P x - P c) / (x - c) - ((m : ℝ) + 1) * c ^ m.toNat) < ε)) := by
    have c1 : m + 1 - 1 = m := by ring1
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((P x - P c) / (x - c) - ((m : ℝ) + 1) * c ^ m.toNat) < ε)) := by (have hyp := Eq.subst (motive := (fun t : ℤ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((P x - P c) / (x - c) - ((m : ℝ) + 1) * c ^ t) < ε)))) c1 s6; simp only [parley_zpow_toNat (n := m) (h := hH1)] at hyp ⊢; exact_mod_cast hyp)
    exact row1
  -- 8. thm:derivative-exp-multiple D := ℝ, h := E, s := −1, r := 1, from 1, 2, 4
  have s8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((E x - E c) / (x - c) - -1 * Real.exp (-1 * c)) < ε)) := by exact (Parley.Stdlib.Exponential.DerivativeExpMultiple.derivative_exp_multiple (D := (Set.univ : Set ℝ)) s1 (h := E) (Set.mapsTo_univ _ _) (s := (-1 : ℝ)) (c := c) (r := (1 : ℝ)) (by norm_num) s2 (by simpa only [Set.mem_univ, forall_const] using s4))
  -- 9. proof
  have s9 : ∀ x : ℝ, h x = P x * E x := by
    intro x
    -- 9.1. calculation
    calc h x = x ^ (m + 1).toNat * Real.exp (-x) := (hH3 x)
      _ = x ^ (m + 1).toNat * Real.exp (-1 * x) := by rw [show Real.exp (-1 * x) = Real.exp (-x) by ring_nf]
      _ = P x * E x := by simp only [hD3, hD4] at ⊢
  -- 10. thm:derivative-product-by-rule D := ℝ, f := P, g := E, L := (m + 1)·c^m, M := (−1)·exp((−1)·c), from 1, 7, 8, 9
  have s10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - (((m : ℝ) + 1) * c ^ m.toNat * E c + P c * (-1 * Real.exp (-1 * c)))) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeProductByRule.derivative_product_by_rule (D := (Set.univ : Set ℝ)) s1 (f := P) (Set.mapsTo_univ _ _) (g := E) (Set.mapsTo_univ _ _) (h := h) (Set.mapsTo_univ _ _) (c := c) (L := ((m : ℝ) + 1) * c ^ m.toNat) (M := -1 * Real.exp (-1 * c)) (by simpa only [Set.mem_univ, forall_const] using s9) s7 s8)
  -- 11. algebra, from D3, D4
  have s11 : ((m : ℝ) + 1) * c ^ m.toNat * E c + P c * (-1 * Real.exp (-1 * c)) = ((m : ℝ) + 1) * c ^ m.toNat * Real.exp (-c) - c ^ (m + 1).toNat * Real.exp (-c) := by
    simp only [hD3, hD4] at ⊢
    push_cast at ⊢
    rw [show Real.exp (-1 * c) = Real.exp (-c) by ring_nf]; ring1
  -- 12. substitute (m + 1)·c^m·E(c) + P(c)·((−1)·exp((−1)·c)) = (m + 1)·c^m·exp(−c) − c^(m + 1)·exp(−c) (line 11) into line 10
  exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - t) < ε)))) s11 s10

end Parley.Proofs.Wiedijk.ETranscendental.PowerTimesExp
