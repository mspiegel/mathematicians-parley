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
public import Mathlib.Data.Set.Function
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

/-! Written from tests/elaborator/a-polynomial-letter-the-define-binds.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APolynomialLetterTheDefineBinds.AQuotientNamedAsThePolynomialBinds

theorem a_quotient_named_as_the_polynomial_binds (p : ℂ → ℂ) (hH1b : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, p z = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * z ^ k.toNat : ℂ))))) (a : ℂ) (hH3 : p a = 0) :
    (∃ n : ℂ → ℂ, Set.MapsTo n (Set.univ : Set ℂ) (Set.univ : Set ℂ) ∧ ((∃ b : ℤ, 0 ≤ b ∧ (∃ a : ℤ → ℂ, Set.MapsTo a (Set.Icc (0 : ℤ) b : Set ℤ) (Set.univ : Set ℂ) ∧ (∀ z : ℂ, n z = (∑ k ∈ Finset.Icc (0 : ℤ) b, (a k * z ^ k.toNat : ℂ))))) ∧ (∀ x : ℂ, p x = (x - a) * n x))) := by
  -- 1. obtain n: thm:remainder, from H1
  obtain ⟨n, _, ⟨s1a, s1b⟩⟩ := (Parley.Items.Stdlib.Polynomials.thm_remainder (p := p) hH1b (a := a))
  -- 2. proof
  have s2 : ∀ x : ℂ, p x = (x - a) * n x := by
    intro x
    -- 2.1. substitute p(a) = 0 (H3) into line 1
    (have hyp := Eq.subst (motive := (fun t : ℂ => p x = (x - a) * n x + t)) hH3 (s1b x); push_cast [add_zero] at hyp ⊢; exact_mod_cast hyp)
  -- 3. exhibit, from 1, 2
  exact ⟨n, Set.mapsTo_univ _ _, ⟨s1a, s2⟩⟩

end Parley.Tests.Elaborator.APolynomialLetterTheDefineBinds.AQuotientNamedAsThePolynomialBinds
