module

public import Counting
public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Data.Set.Basic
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Taylor.BetweenApart
public import Parley.Proofs.Wiedijk.Taylor.BetweenNested
public import Parley.Proofs.Wiedijk.Taylor.DifferentiableWhereALaterDerivativeIs
public import Parley.Proofs.Wiedijk.Taylor.TaylorFirstCase
public import Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialAtCentre
public import Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialReal
public import Parley.Proofs.Wiedijk.Taylor.TaylorStep
public import Parley.Stdlib.Derivatives.DerivativeFunction
public import Parley.Stdlib.Derivatives.NthDerivativesDefined
public import Parley.Stdlib.Taylor.DerivativeFirst
public import Parley.Stdlib.Taylor.DerivativeFirstAtAPoint

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.TaylorForEachDegree

theorem taylor_for_each_degree (a : ℝ) (b : ℝ) (c : ℝ) (hH3 : c ∈ (Set.Ioo a b : Set ℝ)) (K : ℝ) :
    (∀ n : ℤ, 0 ≤ n → (∀ D ∈ 𝒫 (Set.univ : Set ℝ), ∀ g : ℝ → ℝ, Set.MapsTo g D (Set.univ : Set ℝ) → (∀ z ∈ (Set.Ioo a b : Set ℝ), ((Set.Ioo a b : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1)).2 ∧ z ≠ c) ∧ g z = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative g D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) z + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (z - c) ^ (n + 1).toNat → (∃ ξ ∈ (Set.Ioo a b : Set ℝ), (c < ξ ∧ ξ < z ∨ z < ξ ∧ ξ < c) ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1)).1 ξ = K)))) := by
  -- 1. induction on n starting at 0
  intro n h_n
  replace h_n : 0 ≤ n := by omega
  induction n, h_n using LeanBridges.Functions.le_induction with
  | base =>
    -- 1.1. proof
    intro D hK1
    intro g hK2
    intro z hK3
    intro hA1
    -- 1.1.1. thm:taylor-first-case, from A1, H3, K1, K2, K3
    exact (Parley.Proofs.Wiedijk.Taylor.TaylorFirstCase.taylor_first_case (a := a) (b := b) (c := c) hH3 (K := K) (D := D) hK1 (g := g) (Set.mapsTo_univ _ _) (z := z) hK3 hA1.1.1 hA1.1.2 hA1.2)
  | succ n hK4 hIH =>
    intro D hK5
    intro g hK6
    intro z hK7
    intro hA2
    -- 1.2. restate A2
    have s1_2 : (Set.Ioo a b : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2 := by exact hA2.1.1
    -- 1.3. restate A2
    have s1_3 : z ≠ c := by exact hA2.1.2
    -- 1.4. restate A2
    have s1_4 : g z = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative g D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) z + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * (z - c) ^ (n + 1 + 1).toNat := by exact hA2.2
    -- 1.5. proof
    have s1_5 : ∀ t ∈ (Set.Ioo a b : Set ℝ), t ∈ D := by
      intro t hK8
      -- 1.5.1. mun:in-subset, from K8, 1.2
      have s1_5_1 : t ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2 := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2) (u := t) s1_2 hK8)
      -- 1.5.2. thm:differentiable-where-a-later-derivative-is n := n + 1, from K5, K6, 1.5.1
      exact (Parley.Proofs.Wiedijk.Taylor.DifferentiableWhereALaterDerivativeIs.differentiable_where_a_later_derivative_is (D := D) hK5 (f := g) (Set.mapsTo_univ _ _) (n := n + 1) (add_nonneg (hK4) (by norm_num)) (t := t) s1_5_1).1
    -- 1.6. def:subset, from 1.5
    have s1_6 : (Set.Ioo a b : Set ℝ) ⊆ D := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo a b : Set ℝ)) (Y := D))).mpr s1_5
    -- 1.7. proof
    have s1_7 : ∀ t ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε)) := by
      intro t hK9
      -- 1.7.1. mun:in-subset, from K9, 1.2
      have s1_7_1 : t ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2 := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2) (u := t) s1_2 hK9)
      -- 1.7.2. thm:differentiable-where-a-later-derivative-is n := n + 1, from K5, K6, 1.7.1
      exact (Parley.Proofs.Wiedijk.Taylor.DifferentiableWhereALaterDerivativeIs.differentiable_where_a_later_derivative_is (D := D) hK5 (f := g) (Set.mapsTo_univ _ _) (n := n + 1) (add_nonneg (hK4) (by norm_num)) (t := t) s1_7_1).2
    -- 1.8. mun:in-subset, from H3, 1.2
    have s1_8 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2 := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2) (u := c) s1_2 hH3)
    -- 1.9. mun:nth-derivatives-defined k := (n + 1) + 1, from K5, K6, 1.8
    have s1_9 : ∀ j : ℤ, j ∈ Finset.Icc 0 (n + 1 + 1) → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D j).2 := by exact (Parley.Stdlib.Derivatives.NthDerivativesDefined.nth_derivatives_defined (D := D) hK5 (f := g) (Set.mapsTo_univ _ _) (k := n + 1 + 1) (add_nonneg (add_nonneg (hK4) (by norm_num)) (by norm_num)) (c := c) s1_8)
    -- 1.10. def:range-between a := 0, b := (n + 1) + 1
    have r1309_1 : 0 ≤ n + 1 := by linarith only [hK4]
    have r1309_2 : n + 1 ≤ n + 1 + 1 := by linarith
    have s1_10 : n + 1 ∈ Finset.Icc (0 : ℤ) (n + 1 + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := n + 1) (a := (0 : ℤ)) (b := n + 1 + 1))).mpr ⟨r1309_1, r1309_2⟩
    -- 1.11. instantiate j := n + 1 in line 1.9, from 1.10
    have s1_11 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1)).2 := by exact (s1_9 (n + 1) s1_10)
    -- 1.12. mun:set-builder-subset
    have s1_12 : {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))} ⊆ (Set.univ : Set ℝ) := by simpa only [Set.sep_univ, Set.mem_ofPred_eq, gt_iff_lt] using (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun t : ℝ => ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε)))) (X := (Set.univ : Set ℝ)))
    -- 1.13. mun:derivative-function, from K5, K6
    have s1_13 : Set.MapsTo (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))} (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Derivatives.DerivativeFunction.derivative_function (D := D) hK5 (f := g) (Set.mapsTo_univ _ _))
    -- 1.14. thm:derivative-first k := n, from K5, K6
    have s1_14 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} n).1 (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} n).2 (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1)).2 := by exact (Parley.Stdlib.Taylor.DerivativeFirst.derivative_first (D := D) hK5 (f := g) (Set.mapsTo_univ _ _) (k := n) hK4)
    -- 1.15. substitute (g′)⁽ⁿ⁾ = g⁽ⁿ⁺¹⁾ (line 1.14) into line 1.11
    have s1_15 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} n).2 := by simpa only [(s1_14.symm).1] using s1_11
    set P : ℝ → ℝ := (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative g D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) with hD1
    set Q : ℝ → ℝ := (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) with hD2
    -- 1.16. D1
    have s1_16 : P = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative g D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := by simp (disch := omega) only [hD1]
    -- 1.17. D2
    have s1_17 : Q = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := by simp (disch := omega) only [hD2]
    -- 1.18. thm:taylor-polynomial-real n := n + 1, from K5, K6, 1.11
    -- 1.19. substitute P = the Taylor polynomial of g of degree n + 1 at c (line 1.16) into line 1.18
    -- 1.20. thm:taylor-polynomial-real D := {t ∈ ℝ : g is differentiable at t}, f := g′, from 1.12, 1.13, 1.15
    -- 1.21. substitute Q = the Taylor polynomial of g′ of degree n at c (line 1.17) into line 1.20
    -- 1.22. thm:taylor-polynomial-at-centre n := n + 1, from K5, K6, 1.11, 1.16, 1.19
    have s1_22 : P c = g c := by exact (Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialAtCentre.taylor_polynomial_at_centre (D := D) hK5 (f := g) (Set.mapsTo_univ _ _) (n := n + 1) (add_nonneg (hK4) (by norm_num)) (c := c) s1_11 (P := P) s1_16)
    -- 1.23. substitute P = the Taylor polynomial of g of degree n + 1 at c (line 1.16) into line 1.4
    have s1_23 : g z = P z + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * (z - c) ^ (n + 1 + 1).toNat := Eq.subst (motive := (fun t : ℝ → ℝ => g z = t z + K / (LeanBridges.Counting.factorial (n + 1 + 1) : ℝ) * (z - c) ^ (n + 1 + 1).toNat)) s1_16.symm s1_4
    -- 1.24. obtain w: thm:taylor-step f := g, from H3, K5, K6, K7, 1.3, 1.6, 1.7, 1.11, 1.16, 1.17, 1.19, 1.21, 1.22, 1.23
    obtain ⟨w, s1_24a, ⟨s1_24b, s1_24c⟩⟩ := (Parley.Proofs.Wiedijk.Taylor.TaylorStep.taylor_step (D := D) hK5 (f := g) (Set.mapsTo_univ _ _) (a := a) (b := b) s1_6 (c := c) hH3 (z := z) hK7 s1_3 s1_7 (n := n) hK4 (K := K) s1_11 (P := P) s1_16 (Q := Q) s1_17 s1_22 s1_23)
    -- 1.25. substitute Q = the Taylor polynomial of g′ of degree n at c (line 1.17) into line 1.24
    have s1_25 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) w = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) w + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (w - c) ^ (n + 1).toNat := Eq.subst (motive := (fun t : ℝ → ℝ => (fun a : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs ((g x - g a) / (x - a) - L) < ε)))) w = t w + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (w - c) ^ (n + 1).toNat)) s1_17 s1_24c
    -- 1.26. thm:derivative-first k := n + 1, from K5, K6
    have s1_26 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (n + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (n + 1)).2 (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2 := by exact (Parley.Stdlib.Taylor.DerivativeFirst.derivative_first (D := D) hK5 (f := g) (Set.mapsTo_univ _ _) (k := n + 1) (add_nonneg (hK4) (by norm_num)))
    -- 1.27. substitute (g′)⁽ⁿ⁺¹⁾ = g⁽⁽ⁿ⁺¹⁾⁺¹⁾ (line 1.26) into line 1.2
    have s1_27 : (Set.Ioo a b : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (n + 1)).2 := by simpa only [(s1_26.symm).1] using s1_2
    -- 1.28. thm:between-apart, from 1.24
    have s1_28 : w ≠ c := by exact (Parley.Proofs.Wiedijk.Taylor.BetweenApart.between_apart (c := c) (z := z) (w := w) s1_24b)
    -- 1.29. instantiate D := {t ∈ ℝ : g is differentiable at t}, g := g′, z := w in IH, from 1.12, 1.13, 1.24, 1.25, 1.27, 1.28
    have s1_29 : ∃ ξ ∈ (Set.Ioo a b : Set ℝ), (c < ξ ∧ ξ < w ∨ w < ξ ∧ ξ < c) ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (n + 1)).1 ξ = K := by exact (hIH {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))} s1_12 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) (Set.mapsTo_univ _ _) w s1_24a ⟨⟨s1_27, s1_28⟩, s1_25⟩)
    -- 1.30. obtain ξ from line 1.29
    obtain ⟨ξ, s1_30a, ⟨s1_30b, s1_30c⟩⟩ := s1_29
    -- 1.31. mun:in-subset, from 1.2, 1.30
    have s1_31 : ξ ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2 := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).2) (u := ξ) s1_2 s1_30a)
    -- 1.32. mun:derivative-first-at-a-point k := n + 1, from K5, K6, 1.31
    have s1_32 : (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).1 ξ = (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} (n + 1)).1 ξ := by exact (Parley.Stdlib.Taylor.DerivativeFirstAtAPoint.derivative_first_at_a_point (D := D) hK5 (f := g) (Set.mapsTo_univ _ _) (k := n + 1) (add_nonneg (hK4) (by norm_num)) (c := ξ) s1_31)
    -- 1.33. transitivity, from 1.32, 1.30
    have s1_33 : (Parley.Items.Stdlib.Derivatives.nthDerivative g D (n + 1 + 1)).1 ξ = K := by exact Eq.trans s1_32 s1_30c
    -- 1.34. thm:between-nested, from 1.24, 1.30
    have s1_34 : c < ξ ∧ ξ < z ∨ z < ξ ∧ ξ < c := by exact (Parley.Proofs.Wiedijk.Taylor.BetweenNested.between_nested (c := c) (z := z) (w := w) (ξ := ξ) s1_24b s1_30b)
    -- 1.35. exhibit, from 1.30, 1.33, 1.34
    exact ⟨ξ, s1_30a, ⟨s1_34, s1_33⟩⟩

end Parley.Proofs.Wiedijk.Taylor.TaylorForEachDegree
