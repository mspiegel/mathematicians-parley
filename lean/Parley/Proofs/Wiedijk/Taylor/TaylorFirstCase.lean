module

public import Counting
public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Taylor.DifferentiableWhereALaterDerivativeIs
public import Parley.Proofs.Wiedijk.Taylor.EqualSlopesBetween
public import Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialOfDegreeZero
public import Parley.Proofs.Wiedijk.Taylor.ZerothDerivativeAtAPoint
public import Parley.Stdlib.Derivatives.DerivativeFunction
public import Parley.Stdlib.Derivatives.DerivativeLinear
public import Parley.Stdlib.Derivatives.DerivativeValue
public import Parley.Stdlib.Taylor.DerivativeFirst
public import Parley.Stdlib.Taylor.DerivativeFirstAtAPoint

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.TaylorFirstCase

theorem taylor_first_case (a : ℝ) (b : ℝ) (c : ℝ) (hH3 : c ∈ (Set.Ioo a b : Set ℝ)) (K : ℝ) (D : Set ℝ) (hH5 : D ⊆ (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH6 : Set.MapsTo g D (Set.univ : Set ℝ)) (z : ℝ) (hH7 : z ∈ (Set.Ioo a b : Set ℝ)) (hH8 : (Set.Ioo a b : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).2) (hH9 : z ≠ c) (hH10 : g z = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative g D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) z + K / (LeanBridges.Counting.factorial (0 + 1 : ℤ) : ℝ) * (z - c) ^ (0 + 1)) :
    (∃ ξ ∈ (Set.Ioo a b : Set ℝ), (c < ξ ∧ ξ < z ∨ z < ξ ∧ ξ < c) ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).1 ξ = K) := by
  -- 1. proof
  have s1 : ∀ t ∈ (Set.Ioo a b : Set ℝ), t ∈ D := by
    intro t hK1
    -- 1.1. mun:in-subset, from H8, K1
    have s1_1 : t ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).2 := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).2) (u := t) hH8 hK1)
    -- 1.2. thm:differentiable-where-a-later-derivative-is n := 0, from H5, H6, 1.1
    exact (Parley.Proofs.Wiedijk.Taylor.DifferentiableWhereALaterDerivativeIs.differentiable_where_a_later_derivative_is (D := D) hH5 (f := g) (Set.mapsTo_univ _ _) (n := (0 : ℤ)) (by norm_num) (t := t) s1_1).1
  -- 2. def:subset, from 1
  have s2 : (Set.Ioo a b : Set ℝ) ⊆ D := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo a b : Set ℝ)) (Y := D))).mpr s1
  -- 3. proof
  have s3 : ∀ t ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε)) := by
    intro t hK2
    -- 3.1. mun:in-subset, from H8, K2
    have s3_1 : t ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).2 := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).2) (u := t) hH8 hK2)
    -- 3.2. thm:differentiable-where-a-later-derivative-is n := 0, from H5, H6, 3.1
    exact (Parley.Proofs.Wiedijk.Taylor.DifferentiableWhereALaterDerivativeIs.differentiable_where_a_later_derivative_is (D := D) hH5 (f := g) (Set.mapsTo_univ _ _) (n := (0 : ℤ)) (by norm_num) (t := t) s3_1).2
  -- 4. mun:in-subset, from H3, 2
  have s4 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := D) (u := c) s2 hH3)
  -- 5. membership, from H6, 4
  -- 6. thm:taylor-polynomial-of-degree-zero f := g, x := z, from H5, H6, 4
  have s6 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative g D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) z = g c := by exact (Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialOfDegreeZero.taylor_polynomial_of_degree_zero (D := D) hH5 (f := g) (Set.mapsTo_univ _ _) (c := c) s4 (x := z))
  set r : ℝ → ℝ := fun t : ℝ => K * t + (g c - K * c) with hD1
  -- 7. D1
  have s7 : ∀ t : ℝ, r t = K * t + (g c - K * c) := by simp (disch := omega) only [hD1, implies_true]
  -- 8. mun:function-into
  -- 9. mun:subset-self X := ℝ
  have s9 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 10. proof
  have s10 : ∀ t : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((r x - r t) / (x - t) - K) < ε)) := by
    intro t
    -- 10.1. mun:open-interval-real a := t − 1, b := t + 1
    have s10_1 : (Set.Ioo (t - 1) (t + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := t - 1) (b := t + 1))
    -- 10.2. thm:derivative-linear D := ℝ, h := r, m := K, b := g(c) − K·c, c := t, r := 1, from 5, 7, 8, 9, 10.1
    exact (Parley.Stdlib.Derivatives.DerivativeLinear.derivative_linear (D := (Set.univ : Set ℝ)) s9 (h := r) (Set.mapsTo_univ _ _) (m := K) (b := g c - K * c) (c := t) (r := (1 : ℝ)) (by norm_num) s10_1 (by simpa only [Set.mem_univ, forall_const] using s7))
  -- 11. proof
  have s11 : ∀ t : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((r x - r t) / (x - t) - L) < ε)) := by
    intro t
    -- 11.1. instantiate t := t in line 10
    have s11_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((r x - r t) / (x - t) - K) < ε)) := by exact (s10 t)
    -- 11.2. def:differentiable-at f := r, c := t, from 11.1
    exact ⟨K, s11_1⟩
  -- 12. calculation
  have s12 : g c = r c := by
    calc g c = K * c + (g c - K * c) := by ring1
      _ = r c := by simp (disch := omega) only [hD1]
  -- 13. def:factorial
  have s13 : (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) = 1 := by exact Parley.Items.Stdlib.Counting.def_factorial_2
  -- 14. calculation
  have s14 : g z = r z := by
    calc g z = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative g D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) z + K / (LeanBridges.Counting.factorial (0 + 1 : ℤ) : ℝ) * (z - c) ^ (0 + 1) := hH10
      _ = g c + K / (LeanBridges.Counting.factorial (0 + 1 : ℤ) : ℝ) * (z - c) ^ (0 + 1) := congrArg (fun t : ℝ => t + K / (LeanBridges.Counting.factorial (0 + 1 : ℤ) : ℝ) * (z - c) ^ (0 + 1)) s6
      _ = g c + K / (LeanBridges.Counting.factorial (1 : ℤ) : ℝ) * (z - c) ^ 1 := by norm_num
      _ = g c + K / 1 * (z - c) ^ 1 := by
          have e_w : (LeanBridges.Counting.factorial (1 : ℤ) : ℝ) = 1 := by have h := congrArg (fun x : ℤ => (x : ℝ)) s13; push_cast at h ⊢; linear_combination h
          exact congrArg (fun t : ℝ => g c + K / t * (z - c) ^ 1) e_w
      _ = K * z + (g c - K * c) := by
          refine (show g c + K / 1 * (z - c) ^ 1 = K * z + (g c - K * c) ↔ g c + K * (z - c) = K * z + (g c - K * c) by simp only [div_one, pow_one]).mpr ?_
          ring1
      _ = r z := by simp (disch := omega) only [hD1]
  -- 15. obtain ξ: thm:equal-slopes-between, from H3, H5, H6, H7, H9, 2, 3, 8, 11, 12, 14
  obtain ⟨ξ, s15a, ⟨s15b, s15c⟩⟩ := (Parley.Proofs.Wiedijk.Taylor.EqualSlopesBetween.equal_slopes_between (D := D) hH5 (f := g) (Set.mapsTo_univ _ _) (g := r) (a := a) (b := b) s2 (c := c) hH3 (z := z) hH7 hH9 s3 s11 s12 s14)
  -- 16. instantiate t := ξ in line 10
  have s16 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((r x - r ξ) / (x - ξ) - K) < ε)) := by exact (s10 ξ)
  -- 17. thm:derivative-value D := ℝ, f := r, c := ξ, L := K, from 8, 9, 16
  have s17 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((r x - r c) / (x - c) - L) < ε)))) ξ = K := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.univ : Set ℝ)) s9 (f := r) (Set.mapsTo_univ _ _) (c := ξ) (L := K) s16).2
  -- 18. mun:in-subset, from H8, 15
  have s18 : ξ ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).2 := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).2) (u := ξ) hH8 s15a)
  -- 19. mun:derivative-first-at-a-point k := 0, from H5, H6, 18
  have s19 : (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).1 ξ = (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (0 : ℤ)).1 ξ := by exact (Parley.Stdlib.Taylor.DerivativeFirstAtAPoint.derivative_first_at_a_point (D := D) hH5 (f := g) (Set.mapsTo_univ _ _) (k := (0 : ℤ)) (by norm_num) (c := ξ) s18)
  -- 20. thm:derivative-first k := 0, from H5, H6
  have s20 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (0 : ℤ)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (0 : ℤ)).2 (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).2 := by exact (Parley.Stdlib.Taylor.DerivativeFirst.derivative_first (D := D) hH5 (f := g) (Set.mapsTo_univ _ _) (k := (0 : ℤ)) (by norm_num))
  -- 21. substitute (g′)⁽⁰⁾ = g⁽⁰⁺¹⁾ (line 20) into line 18
  have s21 : ξ ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (0 : ℤ)).2 := by simpa only [(s20.symm).1] using s18
  -- 22. mun:set-builder-subset
  have s22 : {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))} ⊆ (Set.univ : Set ℝ) := by simpa only [Set.sep_univ, Set.mem_ofPred_eq, gt_iff_lt] using (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun t : ℝ => ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε)))) (X := (Set.univ : Set ℝ)))
  -- 23. mun:derivative-function, from H5, H6
  have s23 : Set.MapsTo (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))} (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Derivatives.DerivativeFunction.derivative_function (D := D) hH5 (f := g) (Set.mapsTo_univ _ _))
  -- 24. thm:zeroth-derivative-at-a-point D := {t ∈ ℝ : g is differentiable at t}, f := g′, from 21, 22, 23
  have s24 : (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (0 : ℤ)).1 ξ = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ := by exact (Parley.Proofs.Wiedijk.Taylor.ZerothDerivativeAtAPoint.zeroth_derivative_at_a_point (D := {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))}) s22 (f := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))))) (Set.mapsTo_univ _ _) (c := ξ) s21)
  -- 25. calculation
  have s25 : (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).1 ξ = K := by
    calc (Parley.Items.Stdlib.Derivatives.nthDerivative g D (0 + 1 : ℤ)).1 ξ = (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (0 : ℤ)).1 ξ := s19
      _ = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ := s24
      _ = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((r x - r c) / (x - c) - L) < ε)))) ξ := s15c
      _ = K := s17
  -- 26. exhibit, from 15, 25
  exact ⟨ξ, s15a, ⟨s15b, s25⟩⟩

end Parley.Proofs.Wiedijk.Taylor.TaylorFirstCase
