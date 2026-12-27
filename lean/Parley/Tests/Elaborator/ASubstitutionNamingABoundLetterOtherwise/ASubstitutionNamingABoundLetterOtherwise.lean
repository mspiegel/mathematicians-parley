module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-substitution-naming-a-bound-letter-otherwise.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASubstitutionNamingABoundLetterOtherwise.ASubstitutionNamingABoundLetterOtherwise

theorem a_substitution_naming_a_bound_letter_otherwise (n : ℤ) (hH1 : 0 < n) (a : ℤ) (m : ℤ) (hH3 : 0 ≤ m) (h : ℤ) (hH4 : 0 ≤ h) (hH5 : m = h) (hH6 : (∏ x ∈ Finset.Icc (1 : ℤ) n, (x : ℤ)) ≡ a ^ m.toNat [ZMOD (7 : ℤ)]) :
    (∏ k ∈ Finset.Icc (1 : ℤ) n, (k : ℤ)) ≡ a ^ h.toNat [ZMOD (7 : ℤ)] := by
  -- 1. substitute m = h (H5) into H6
  (have hyp := Eq.subst (motive := (fun t : ℤ => (∏ x ∈ Finset.Icc (1 : ℤ) n, (x : ℤ)) ≡ a ^ t.toNat [ZMOD (7 : ℤ)])) hH5 hH6; push_cast at hyp ⊢; exact_mod_cast hyp)

end Parley.Tests.Elaborator.ASubstitutionNamingABoundLetterOtherwise.ASubstitutionNamingABoundLetterOtherwise
