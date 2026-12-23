module

public import Counting
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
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
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Taylor.EqualSlopesBetween
public import Parley.Proofs.Wiedijk.Taylor.RemainderTermDerivative
public import Parley.Stdlib.Derivatives.DerivativeSumByRule
public import Parley.Stdlib.Derivatives.DerivativeValue
public import Parley.Stdlib.Taylor.TaylorPolynomialDerivative

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.TaylorStep

theorem taylor_step (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (a : ℝ) (b : ℝ) (hH5 : (Set.Ioo a b : Set ℝ) ⊆ D) (c : ℝ) (hH6 : c ∈ (Set.Ioo a b : Set ℝ)) (z : ℝ) (hH7 : z ∈ (Set.Ioo a b : Set ℝ)) (hH8 : z ≠ c) (hH9 : ∀ t ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))) (n : ℤ) (hH10 : 0 ≤ n) (K : ℝ) (hH12 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).2) (P : ℝ → ℝ) (hH14 : P = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ))) (Q : ℝ → ℝ) (hH16 : Q = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ))) (hH17 : P c = f c) (hH18 : f z = P z + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * (z - c) ^ (n + 1 + 1).toNat) :
    (∃ w ∈ (Set.Ioo a b : Set ℝ), (c < w ∧ w < z ∨ z < w ∧ w < c) ∧ (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) w = Q w + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (w - c) ^ (n + 1).toNat) := by
  set r : ℝ → ℝ := fun t : ℝ => K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * (t - c) ^ (n + 1 + 1).toNat with hD1
  set g : ℝ → ℝ := fun t : ℝ => P t + r t with hD2
  -- 1. D1
  have s1 : ∀ t : ℝ, r t = K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * (t - c) ^ (n + 1 + 1).toNat := by simp (disch := omega) only [hD1, implies_true]
  -- 2. mun:function-into
  -- 3. mun:function-into
  -- 4. D2
  have s4 : ∀ t : ℝ, g t = P t + r t := by simp (disch := omega) only [hD2, implies_true]
  -- 5. mun:subset-self X := ℝ
  have s5 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 6. thm:taylor-polynomial-derivative, from H1, H2, H12, H13, H14, H15, H16
  have s6 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((P a - P x) / (a - x) - Q x) < ε)) := by exact (Parley.Stdlib.Taylor.TaylorPolynomialDerivative.taylor_polynomial_derivative (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (n := n) hH10 (c := c) hH12 (P := P) hH14 (Q := Q) hH16)
  -- 7. thm:remainder-term-derivative n := n + 1, from 1, 2
  have s7 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((r a - r x) / (a - x) - K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat) < ε)) := by exact (Parley.Proofs.Wiedijk.Taylor.RemainderTermDerivative.remainder_term_derivative (c := c) (K := K) (n := n + 1) (add_nonneg (hH10) (by norm_num)) (r := r) s1)
  -- 8. proof
  have s8 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - (Q x + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat)) < ε)) := by
    intro x
    -- 8.1. instantiate x := x in line 6
    have s8_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((P a - P x) / (a - x) - Q x) < ε)) := by exact (s6 x)
    -- 8.2. instantiate x := x in line 7
    have s8_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((r a - r x) / (a - x) - K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat) < ε)) := by exact (s7 x)
    -- 8.3. thm:derivative-sum-by-rule D := ℝ, f := P, g := r, h := g, c := x, L := Q(x), M := K/(n + 1)!·(x − c)ⁿ⁺¹, from H13, 2, 3, 4, 5, 8.1, 8.2
    exact (Parley.Stdlib.Derivatives.DerivativeSumByRule.derivative_sum_by_rule (D := (Set.univ : Set ℝ)) s5 (f := P) (Set.mapsTo_univ _ _) (g := r) (Set.mapsTo_univ _ _) (h := g) (Set.mapsTo_univ _ _) (c := x) (L := Q x) (M := K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat) (by simpa only [Set.mem_univ, forall_const] using s4) s8_1 s8_2)
  -- 9. proof
  have s9 : ∀ x : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - L) < ε)) := by
    intro x
    -- 9.1. instantiate x := x in line 8
    have s9_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - (Q x + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat)) < ε)) := by exact (s8 x)
    -- 9.2. def:differentiable-at f := g, c := x, from 9.1
    exact ⟨Q x + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat, s9_1⟩
  -- 10. mun:nat0-successor k := n + 1
  have s10 : 0 < n + 1 + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := n + 1) (add_nonneg (hH10) (by norm_num)))
  -- 11. mun:zero-power n := (n + 1) + 1, from 10
  have s11 : (0 ^ (n + 1 + 1).toNat : ℤ) = 0 := by exact (Parley.Items.Stdlib.Numbers.mun_zero_power (n := n + 1 + 1) s10)
  -- 12. algebra
  have s12 : c - c = 0 := by ring1
  -- 13. calculation
  have s13 : f c = g c := by
    calc f c = P c := hH17.symm
      _ = P c + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * 0 := by have hz1 : (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) ≠ 0 := (by positivity); field
      _ = P c + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * 0 ^ (n + 1 + 1).toNat := by
          have e_w : (0 : ℝ) = 0 ^ (n + 1 + 1).toNat := by have h := congrArg (fun x : ℤ => (x : ℝ)) s11.symm; push_cast at h; linear_combination h
          exact congrArg (fun t : ℝ => P c + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * t) e_w
      _ = P c + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * (c - c) ^ (n + 1 + 1).toNat := congrArg (fun t : ℝ => P c + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * t ^ (n + 1 + 1).toNat) s12.symm
      _ = P c + r c := by simp (disch := omega) only [hD1]
      _ = g c := by simp (disch := omega) only [hD2]
  -- 14. calculation
  have s14 : f z = g z := by
    calc f z = P z + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * (z - c) ^ (n + 1 + 1).toNat := hH18
      _ = P z + r z := by simp (disch := omega) only [hD1]
      _ = g z := by simp (disch := omega) only [hD2]
  -- 15. obtain w: thm:equal-slopes-between, from H1, H2, H5, H6, H7, H8, H9, 3, 9, 13, 14
  obtain ⟨w, s15a, ⟨s15b, s15c⟩⟩ := (Parley.Proofs.Wiedijk.Taylor.EqualSlopesBetween.equal_slopes_between (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (g := g) (a := a) (b := b) hH5 (c := c) hH6 (z := z) hH7 hH8 hH9 s9 s13 s14)
  -- 16. instantiate x := w in line 8
  have s16 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (w - δ) (w + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - w) ∧ abs (x - w) < δ → abs ((g x - g w) / (x - w) - (Q w + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (w - c) ^ (n + 1).toNat)) < ε)) := by exact (s8 w)
  -- 17. thm:derivative-value D := ℝ, f := g, c := w, L := Q(w) + K/(n + 1)!·(w − c)ⁿ⁺¹, from 3, 5, 16
  have s17 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) w = Q w + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (w - c) ^ (n + 1).toNat := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.univ : Set ℝ)) s5 (f := g) (Set.mapsTo_univ _ _) (c := w) (L := Q w + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (w - c) ^ (n + 1).toNat) s16).2
  -- 18. transitivity, from 15, 17
  have s18 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) w = Q w + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (w - c) ^ (n + 1).toNat := by exact Eq.trans s15c s17
  -- 19. exhibit, from 15, 18
  exact ⟨w, s15a, ⟨s15b, s18⟩⟩

end Parley.Proofs.Wiedijk.Taylor.TaylorStep
