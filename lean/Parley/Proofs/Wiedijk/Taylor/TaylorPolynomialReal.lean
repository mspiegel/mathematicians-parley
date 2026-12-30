module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Items.Stdlib.Taylor
public import Parley.Stdlib.Derivatives.NthDerivativeValue
public import Parley.Stdlib.Derivatives.NthDerivativesDefined

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialReal

theorem taylor_polynomial_real (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (n : ℤ) (hH3 : 0 ≤ n) (c : ℝ) (hH5 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D n).2) :
    True ∧ True := by
  -- 1. mun:nth-derivatives-defined k := n, from H1, H5
  have s1 : ∀ j : ℤ, j ∈ Finset.Icc 0 n → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D j).2 := by exact (Parley.Stdlib.Derivatives.NthDerivativesDefined.nth_derivatives_defined (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (k := n) hH3 (c := c) hH5)
  -- 2. proof
  -- what this block shows, Lean's types give
  set! R : ℝ → ℝ := (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) with hD1
  -- 3. D1
  have s3 : R = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := by simp (disch := omega) only [hD1]
  -- 4. proof
  -- what this block shows, Lean's types give
  -- 5. mun:function-into, from 4
  -- 6. def:taylor-polynomial, from H5
  have s6 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) := rfl
  -- 7. transitivity, from 6, 3
  have s7 : (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) = R := by exact Eq.trans s6 s3.symm
  -- 8. substitute the Taylor polynomial of f of degree n at c = R (line 7) into line 5
  -- 9. join 2, 8
  exact ⟨trivial, trivial⟩

end Parley.Proofs.Wiedijk.Taylor.TaylorPolynomialReal
