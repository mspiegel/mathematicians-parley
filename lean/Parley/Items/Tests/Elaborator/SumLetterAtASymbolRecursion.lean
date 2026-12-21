module

public import Parley.Items.Stdlib.Derivatives
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset

/-! Written from tests/elaborator/sum-letter-at-a-symbol-recursion.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.SumLetterAtASymbolRecursion

theorem def_derived_sum (c : ℝ) (f : ℝ → ℝ) (D_f : Set ℝ) (n : ℤ) (hn : 0 ≤ n) :
    (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f k).1 c : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f k).1 c : ℝ)) :=
  by rfl

theorem def_derived_map (c : ℝ) (f : ℝ → ℝ) (D_f : Set ℝ) (n : ℤ) (hn : 0 ≤ n) :
    (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f k).1 c : ℝ)) = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f k).1 c : ℝ)) :=
  by rfl

theorem def_powers_map (c : ℝ) (f : ℝ → ℝ) (n : ℤ) (hn : 0 ≤ n) :
    (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (f c * x ^ k.toNat : ℝ)) = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (f c * x ^ k.toNat : ℝ)) :=
  by rfl

end Parley.Items.Tests.Elaborator.SumLetterAtASymbolRecursion
