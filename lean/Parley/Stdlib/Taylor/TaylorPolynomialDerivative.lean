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
public import Mathlib.Basic.SetLike.Basic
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
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Items.Stdlib.Taylor
public import Parley.Stdlib.Derivatives.DerivativeFiniteSum
public import Parley.Stdlib.Derivatives.DerivativeShift
public import Parley.Stdlib.Derivatives.NthDerivativeValue
public import Parley.Stdlib.Derivatives.NthDerivativesDefined
public import Parley.Stdlib.Taylor.DerivativeFirst
public import Parley.Stdlib.Taylor.DerivativeFirstAtAPoint

/-! Written from corpus/stdlib/taylor.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Taylor.TaylorPolynomialDerivative

theorem taylor_polynomial_derivative (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (n : ℤ) (hH3 : 0 ≤ n) (c : ℝ) (hH5 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).2) (P : ℝ → ℝ) (hH7 : P = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ))) (Q : ℝ → ℝ) (hH9 : Q = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ))) :
    (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((P a - P x) / (a - x) - Q x) < ε))) := by
  set! a : ℤ → ℝ := fun k : ℤ => @ite _ (k ≤ n + 1) (Classical.propDecidable (k ≤ n + 1)) ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ)) 0 with hD2
  -- 1. mun:nth-derivatives-defined k := n + 1, from H1, H5
  have s1 : ∀ j : ℤ, j ∈ Finset.Icc 0 (n + 1) → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D j).2 := by exact (Parley.Stdlib.Derivatives.NthDerivativesDefined.nth_derivatives_defined (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (k := n + 1) (add_nonneg (hH3) (by norm_num)) (c := c) hH5)
  -- 2. proof
  have s2 : ∀ k : ℤ, k ∈ Finset.Icc 0 (n + 1) → a k = (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 2.1. mun:range-bounds a := 0, b := n + 1, from K1
    have s2_1 : k ≤ n + 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := n + 1) (k := k) hK1)
    -- 2.2. D2, from 2.1
    simp (disch := omega) only [hD2, ↓ite_eq_left s2_1]
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. mun:function-into, from 3
  set! g : ℝ → ℝ := fun t : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (a k * t ^ k.toNat : ℝ) with hD3
  -- 5. D3
  have s5 : ∀ t : ℝ, g t = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (a k * t ^ k.toNat : ℝ)) := by simp (disch := omega) only [hD3, implies_true]
  -- 6. proof
  -- what this block shows, Lean's types give
  -- 7. mun:function-into, from 6
  -- 8. D1, from H5
  have s8 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := rfl
  -- 9. transitivity, from H7, 8
  have s9 : P = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := by exact Eq.trans hH7 s8
  -- 10. proof
  have s10 : ∀ s : ℝ, P s = g (s - c) := by
    intro s
    -- 10.1. substitute line 9
    have s10_1 : P s = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (s - c) ^ k.toNat : ℝ)) := congrArg (fun t : ℝ → ℝ => t s) s9
    -- 10.2. restate 10.1
    have s10_2 : P s = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (s - c) ^ k.toNat : ℝ)) := by exact s10_1
    -- 10.3. proof
    have s10_3 : ∀ k : ℤ, k ∈ Finset.Icc 0 (n + 1) → (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (s - c) ^ k.toNat = a k * (s - c) ^ k.toNat := by
      intro k hK5
      have hK5_bounds := Finset.mem_Icc.mp hK5
      -- 10.3.1. instantiate k := k in line 2, from K5
      have s10_3_1 : a k = (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) := by exact (s2 k hK5)
      -- 10.3.2. substitute a(k) = f⁽ᵏ⁾(c)/k! (line 10.3.1)
      exact congrArg (fun t : ℝ => t * (s - c) ^ k.toNat) s10_3_1.symm
    -- 10.4. membership, from 4
    -- 10.5. proof
    -- what this block shows, Lean's types give
    -- 10.6. calculation
    calc P s = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (s - c) ^ k.toNat : ℝ)) := s10_2
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (a k * (s - c) ^ k.toNat : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (s - c) ^ k.toNat)) (u := (fun k : ℤ => a k * (s - c) ^ k.toNat)) (a := (0 : ℤ)) (b := n + 1) s10_3)
      _ = g (s - c) := by simp (disch := omega) only [hD3]
  -- 11. thm:derivative-first k := n, from H1
  have s11 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} n).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} n).2 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).2 := by exact (Parley.Stdlib.Taylor.DerivativeFirst.derivative_first (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (k := n) hH3)
  -- 12. substitute (f′)⁽ⁿ⁾ = f⁽ⁿ⁺¹⁾ (line 11) into H5
  have s12 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} n).2 := by simpa only [(s11.symm).1] using hH5
  -- 13. D1, from 12
  have s13 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := rfl
  -- 14. transitivity, from H9, 13
  have s14 : Q = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := by exact Eq.trans hH9 s13
  -- 15. proof
  intro x
  -- 15.1. mun:subset-self X := ℝ
  have s15_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 15.2. mun:open-interval-real a := (x − c) − 1, b := (x − c) + 1
  have s15_2 : (Set.Ioo (x - c - 1) (x - c + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := x - c - 1) (b := x - c + 1))
  -- 15.3. membership, from 4
  -- 15.4. thm:derivative-finite-sum D := ℝ, r := 1, h := g, c := x − c, from 4, 5, 7, 15.1, 15.2
  have s15_4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - c - δ) (x - c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ b : ℝ, 0 < abs (b - (x - c)) ∧ abs (b - (x - c)) < δ → abs ((g b - g (x - c)) / (b - (x - c)) - (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * (x - c) ^ k.toNat : ℝ))) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeFiniteSum.derivative_finite_sum (D := (Set.univ : Set ℝ)) s15_1 (a := a) (n := n) hH3 (h := g) (Set.mapsTo_univ _ _) (c := x - c) (r := (1 : ℝ)) (by norm_num) s15_2 (by simpa only [Set.mem_univ, forall_const] using s5))
  -- 15.5. thm:derivative-shift h := P, b := c, c := x, from 7, 10, 15.4
  have s15_5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ b : ℝ, 0 < abs (b - x) ∧ abs (b - x) < δ → abs ((P b - P x) / (b - x) - (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * (x - c) ^ k.toNat : ℝ))) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeShift.derivative_shift (g := g) (h := P) (b := c) (c := x) (L := ∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * (x - c) ^ k.toNat : ℝ)) s10 s15_4)
  -- 15.6. substitute line 14
  have s15_6 : Q x = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) x := congrArg (fun t : ℝ → ℝ => t x) s14
  -- 15.7. restate 15.6
  have s15_7 : Q x = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := by exact s15_6
  -- 15.8. proof
  have s15_8 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → ((k : ℝ) + 1) * a (k + 1) * (x - c) ^ k.toNat = (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat := by
    intro k hK8
    have hK8_bounds := Finset.mem_Icc.mp hK8
    -- 15.8.1. mun:range-bounds a := 0, b := n, from K8
    have s15_8_1 : k ≤ n := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := n) (k := k) hK8)
    -- 15.8.2. inequalities, from 15.8.1
    have s15_8_2 : k + 1 ≤ n + 1 := by linarith only [s15_8_1]
    -- 15.8.3. D2, from 15.8.2
    have s15_8_3 : a (k + 1) = (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 c / (LeanBridges.Counting.factorial (k + 1) : ℝ) := by simp (disch := omega) only [hD2, ↓ite_eq_left s15_8_2]
    -- 15.8.4. def:range-between k := k + 1, a := 0, b := n + 1
    have r349_1 : 0 ≤ k + 1 := by linarith only [(Finset.mem_Icc.mp hK8).1]
    have r349_2 : k + 1 ≤ n + 1 := by exact s15_8_2
    have s15_8_4 : k + 1 ∈ Finset.Icc (0 : ℤ) (n + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := k + 1) (a := (0 : ℤ)) (b := n + 1))).mpr ⟨r349_1, r349_2⟩
    -- 15.8.5. instantiate j := k + 1 in line 1, from 15.8.4
    have s15_8_5 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 := by exact (s1 (k + 1) s15_8_4)
    -- 15.8.6. mun:nth-derivative-value k := k + 1, from H1, 15.8.5
    -- 15.8.7. mun:derivative-first-at-a-point, from H1, 15.8.5
    have s15_8_7 : (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 c = (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c := by exact (Parley.Stdlib.Taylor.DerivativeFirstAtAPoint.derivative_first_at_a_point (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (k := k) (le_trans (by norm_num) (Finset.mem_Icc.mp hK8).1) (c := c) s15_8_5)
    -- 15.8.8. def:factorial n := k
    have s15_8_8 : (LeanBridges.Counting.factorial (k + 1) : ℤ) = (LeanBridges.Counting.factorial k : ℤ) * (k + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := k) (le_trans (by norm_num) (Finset.mem_Icc.mp hK8).1))
    -- 15.8.9. calculation
    have r366_2 : 0 < k + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := k) (le_trans (by norm_num) (Finset.mem_Icc.mp hK8).1))
    calc ((k : ℝ) + 1) * a (k + 1) * (x - c) ^ k.toNat = ((k : ℝ) + 1) * ((Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 c / (LeanBridges.Counting.factorial (k + 1) : ℝ)) * (x - c) ^ k.toNat := congrArg (fun t : ℝ => ((k : ℝ) + 1) * t * (x - c) ^ k.toNat) s15_8_3
      _ = ((k : ℝ) + 1) * ((Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 c / ((LeanBridges.Counting.factorial k : ℝ) * ((k : ℝ) + 1))) * (x - c) ^ k.toNat := by
          have e_w : (LeanBridges.Counting.factorial (k + 1) : ℝ) = (LeanBridges.Counting.factorial k : ℝ) * ((k : ℝ) + 1) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s15_8_8; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℝ => ((k : ℝ) + 1) * ((Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 c / t) * (x - c) ^ k.toNat) e_w
      _ = (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat := by have hz1 : (LeanBridges.Counting.factorial k : ℝ) ≠ 0 := (by exact_mod_cast (LeanBridges.Counting.factorial_nat (k) (le_trans (by norm_num) (Finset.mem_Icc.mp hK8).1)).ne'); have hz2 : (k : ℝ) + 1 ≠ 0 := (by exact_mod_cast r366_2.ne'); field
      _ = (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat := congrArg (fun t : ℝ => t / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat) s15_8_7
  -- 15.9. proof
  -- what this block shows, Lean's types give
  -- 15.10. calculation
  have s15_10 : (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * (x - c) ^ k.toNat : ℝ)) = Q x := by
    calc (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * (x - c) ^ k.toNat : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => ((k : ℝ) + 1) * a (k + 1) * (x - c) ^ k.toNat)) (u := (fun k : ℤ => (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat)) (a := (0 : ℤ)) (b := n) s15_8)
      _ = Q x := s15_7.symm
  -- 15.11. substitute Σ(k = 0 to n) (k + 1)·a(k + 1)·(x − c)ᵏ = Q(x) (line 15.10) into line 15.5
  (have hyp := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ b : ℝ, 0 < abs (b - x) ∧ abs (b - x) < δ → abs ((P b - P x) / (b - x) - t) < ε)))) s15_10 s15_5; push_cast at hyp ⊢; exact_mod_cast hyp)

end Parley.Stdlib.Taylor.TaylorPolynomialDerivative
