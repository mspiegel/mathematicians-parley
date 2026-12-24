module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Parley.Items.Stdlib.Polynomials

/-! Written from tests/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Polynomials.APolynomialWrittenOut

theorem a_polynomial_written_out (G : ℂ → ℂ) (hH2 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, G z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) :
    (∃ m : ℤ, 0 ≤ m ∧ (∃ c : ℤ → ℂ, Set.MapsTo c (Set.Icc (0 : ℤ) m : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, G z = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * z ^ k.toNat : ℂ))))) := by
  -- 1. def:polynomial, from H1, H2
  exact hH2

end Parley.Tests.Stdlib.Polynomials.APolynomialWrittenOut
