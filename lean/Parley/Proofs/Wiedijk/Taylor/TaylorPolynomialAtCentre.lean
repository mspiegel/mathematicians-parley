module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Items.Stdlib.Taylor
public import Parley.Proofs.Wiedijk.Taylor.SumAtTheCentre
public import Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialReal
public import Parley.Proofs.Wiedijk.Taylor.ZerothDerivativeAtAPoint
public import Parley.Stdlib.Derivatives.NthDerivativeValue
public import Parley.Stdlib.Derivatives.NthDerivativesDefined

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialAtCentre

theorem taylor_polynomial_at_centre (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (n : ℤ) (hH3 : 0 ≤ n) (c : ℝ) (hH5 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D n).2) (P : ℝ → ℝ) (hH7 : P = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ))) :
    P c = f c := by
  set a : ℤ → ℝ := fun k : ℤ => @ite _ (k ≤ n) (Classical.propDecidable (k ≤ n)) ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ)) 0 with hD1
  -- 1. thm:taylor-polynomial-real, from H1, H2, H5
  -- 2. proof
  have s2 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → a k = (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 2.1. mun:range-bounds a := 0, b := n, from K1
    have s2_1 : k ≤ n := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := n) (k := k) hK1)
    -- 2.2. D1, from 2.1
    simp (disch := omega) only [hD1, ↓ite_eq_left s2_1]
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. mun:function-into, from 3
  -- 5. def:taylor-polynomial, from H5
  have s5 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := rfl
  -- 6. transitivity, from H7, 5
  have s6 : P = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := by exact Eq.trans hH7 s5
  -- 7. algebra
  have s7 : c - c = 0 := by ring1
  -- 8. proof
  have s8 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (c - c) ^ k.toNat = a k * 0 ^ k.toNat := by
    intro k hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    -- 8.1. instantiate k := k in line 2, from K3
    have s8_1 : a k = (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) := by exact (s2 k hK3)
    -- 8.2. calculation
    calc (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (c - c) ^ k.toNat = a k * (c - c) ^ k.toNat := congrArg (fun t : ℝ => t * (c - c) ^ k.toNat) s8_1.symm
      _ = a k * 0 ^ k.toNat := congrArg (fun t : ℝ => a k * t ^ k.toNat) s7
  -- 9. membership, from 4
  -- 10. proof
  -- what this block shows, Lean's types give
  -- 11. thm:sum-at-the-centre, from 4
  have s11 : ∀ m : ℤ, 0 ≤ m → (∑ k ∈ Finset.Icc (0 : ℤ) m, (a k * 0 ^ k.toNat : ℝ)) = a 0 := by exact (Parley.Proofs.Wiedijk.Taylor.SumAtTheCentre.sum_at_the_centre (a := a))
  -- 12. mun:nth-derivatives-defined k := n, from H1, H2, H5
  have s12 : ∀ j : ℤ, j ∈ Finset.Icc 0 n → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D j).2 := by exact (Parley.Stdlib.Derivatives.NthDerivativesDefined.nth_derivatives_defined (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (k := n) hH3 (c := c) hH5)
  -- 13. def:range-between a := 0, b := n
  have r958_1 : 0 ≤ n := by exact hH3
  have s13 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := (0 : ℤ)) (a := (0 : ℤ)) (b := n))).mpr ⟨by norm_num, r958_1⟩
  -- 14. instantiate j := 0 in line 12, from 13
  have s14 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 := by exact (s12 (0 : ℤ) s13)
  -- 15. mun:nth-derivative-value, from H1, H2, 14
  -- 16. thm:zeroth-derivative-at-a-point, from H1, H2, 14
  have s16 : (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c = f c := by exact (Parley.Proofs.Wiedijk.Taylor.ZerothDerivativeAtAPoint.zeroth_derivative_at_a_point (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) s14)
  -- 17. substitute line 6
  have s17 : P c = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) c := congrArg (fun t : ℝ → ℝ => t c) s6
  -- 18. restate 17
  have s18 : P c = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (c - c) ^ k.toNat : ℝ)) := by exact s17
  -- 19. instantiate k := 0 in line 2, from 13
  have s19 : a 0 = (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c / (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) := by exact (s2 (0 : ℤ) s13)
  -- 20. def:factorial
  have s20 : (LeanBridges.Counting.factorial (0 : ℤ) : ℤ) = 1 := by exact Parley.Items.Stdlib.Counting.def_factorial_1
  -- 21. substitute f⁽⁰⁾(c) = f(c) (line 16) into line 15
  -- 22. calculation
  calc P c = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (c - c) ^ k.toNat : ℝ)) := s18
    _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * 0 ^ k.toNat : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (c - c) ^ k.toNat)) (u := (fun k : ℤ => a k * 0 ^ k.toNat)) (a := (0 : ℤ)) (b := n) s8)
    _ = a 0 := by exact (s11 n hH3)
    _ = (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c / (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) := s19
    _ = f c / (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) := congrArg (fun t : ℝ => t / (LeanBridges.Counting.factorial (0 : ℤ) : ℝ)) s16
    _ = f c / 1 := by
        have e_w : (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) = 1 := by have h := congrArg (fun x : ℤ => (x : ℝ)) s20; push_cast at h ⊢; linear_combination h
        exact congrArg (fun t : ℝ => f c / t) e_w
    _ = f c := by
        refine (show f c / 1 = f c ↔ f c = f c by simp only [div_one]).mpr ?_
        ring1

end Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialAtCentre
