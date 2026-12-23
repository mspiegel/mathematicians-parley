module

public import Counting
public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Items.Stdlib.Taylor
public import Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialReal
public import Parley.Proofs.Wiedijk.Taylor.ZerothDerivativeAtAPoint

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialOfDegreeZero

theorem taylor_polynomial_of_degree_zero (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH3 : c ∈ D) (x : ℝ) :
    (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) x = f c := by
  -- 1. membership, from H2, H3
  -- 2. mun:in-subset, from H1, H3
  -- 3. def:nth-derivative
  have s3 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D)) t⟩
  -- 4. substitute
  have s4 : c ∈ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : c ∈ D := by exact hH3
    exact row1
  -- 5. substitute f⁽⁰⁾ = f (line 3) into line 4
  have s5 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 := by simpa only [← (s3.symm).1] using s4
  -- 6. def:taylor-polynomial, from 5
  have s6 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) = (fun y : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (y - c) ^ k.toNat : ℝ)) := rfl
  -- 7. substitute line 6
  have s7 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) x = (fun y : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (y - c) ^ k.toNat : ℝ)) x := rfl
  -- 8. thm:zeroth-derivative-at-a-point, from H1, H2, 5
  have s8 : (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c = f c := by exact (Parley.Proofs.Wiedijk.Taylor.ZerothDerivativeAtAPoint.zeroth_derivative_at_a_point (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) s5)
  -- 9. thm:taylor-polynomial-real n := 0, from H1, H2, 2, 5
  -- 10. proof
  -- what this block shows, Lean's types give
  -- 11. def:factorial
  have s11 : (LeanBridges.Counting.factorial (0 : ℤ) : ℤ) = 1 := by exact Parley.Items.Stdlib.Counting.def_factorial_1
  -- 12. restate 7
  have s12 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) x = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := by exact s7
  -- 13. calculation
  calc (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) x = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := s12
    _ = (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c / (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) * (x - c) ^ 0 := by
        have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D b).1 c / (LeanBridges.Counting.factorial b : ℝ) * (x - c) ^ b.toNat : ℝ)) = (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c / (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) * (x - c) ^ 0 := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat)) (a := (0 : ℤ))))
        exact hI
    _ = f c / (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) * (x - c) ^ 0 := congrArg (fun t : ℝ => t / (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) * (x - c) ^ 0) s8
    _ = f c / 1 * (x - c) ^ 0 := by
        have e_w : (LeanBridges.Counting.factorial (0 : ℤ) : ℝ) = 1 := by have h := congrArg (fun x : ℤ => (x : ℝ)) s11; push_cast at h ⊢; linear_combination h
        exact congrArg (fun t : ℝ => f c / t * (x - c) ^ 0) e_w
    _ = f c := by
        refine (show f c / 1 * (x - c) ^ 0 = f c ↔ f c * (x - c) ^ 0 = f c by simp only [div_one]).mpr ?_
        ring1

end Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialOfDegreeZero
