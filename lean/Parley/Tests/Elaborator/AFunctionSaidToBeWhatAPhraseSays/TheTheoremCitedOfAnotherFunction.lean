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
public import Parley.Tests.Elaborator.AFunctionSaidToBeWhatAPhraseSays.AValueOfAPolynomial

/-! Written from tests/elaborator/a-function-said-to-be-what-a-phrase-says.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionSaidToBeWhatAPhraseSays.TheTheoremCitedOfAnotherFunction

theorem the_theorem_cited_of_another_function (g : ℂ → ℂ) (hH2 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, g z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) :
    (∃ q : ℂ → ℂ, Set.MapsTo q (Set.univ : Set ℂ) (Set.univ : Set ℂ) ∧ ((∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, q z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) ∧ (∀ x : ℂ, g x = (x - 2) * q x + g 2))) := by
  -- 1. thm:a-value-of-a-polynomial p := g, a := 2, from H2
  exact (Parley.Tests.Elaborator.AFunctionSaidToBeWhatAPhraseSays.AValueOfAPolynomial.a_value_of_a_polynomial (p := g) hH2 (a := (2 : ℂ)))

end Parley.Tests.Elaborator.AFunctionSaidToBeWhatAPhraseSays.TheTheoremCitedOfAnotherFunction
