module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.ProductOfMultiples

lemma product_of_multiples (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (hH2 : X.Finite) (a : ℤ) :
    (∏ᶠ x ∈ X, (a * x : ℤ)) = a ^ X.ncard * (∏ᶠ x ∈ X, (x : ℤ)) ∧ True := by
  -- 1. mun:card-nat0, from H2
  have s1 : 0 ≤ (X.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := X) hH2)
  -- 2. mun:product-constant, from H2
  have r1187_1 : 0 ≤ (X.ncard : ℤ) := by exact s1
  have s2 : (∏ᶠ x ∈ X, (a : ℤ)) = a ^ X.ncard := by exact (Parley.Items.Stdlib.Sums.mun_product_constant (X := X) hH2 (c := a))
  -- 3. calculation
  have r1191_1 : 0 ≤ (X.ncard : ℤ) := by exact s1
  have s3 : (∏ᶠ x ∈ X, (a * x : ℤ)) = a ^ X.ncard * (∏ᶠ x ∈ X, (x : ℤ)) := by
    calc (∏ᶠ x ∈ X, (a * x : ℤ)) = (∏ᶠ x ∈ X, (a : ℤ)) * (∏ᶠ x ∈ X, (x : ℤ)) := by
          have hI : (∏ᶠ b ∈ X, (a * b : ℤ)) = (∏ᶠ b ∈ X, (a : ℤ)) * (∏ᶠ b ∈ X, (b : ℤ)) := by exact ((Parley.Items.Stdlib.Sums.mun_product_of_products (t := (fun x : ℤ => a)) (u := (fun x : ℤ => x)) (X := X) hH2))
          exact hI
      _ = a ^ X.ncard * (∏ᶠ x ∈ X, (x : ℤ)) := congrArg (fun t : ℤ => t * (∏ᶠ x ∈ X, (x : ℤ))) s2
  -- 4. mun:product-integer, from H1, H2
  -- 5. mun:power-integer, from 1
  -- 6. membership, from 3, 4, 5
  -- 7. join 3, 6
  have s7 : (∏ᶠ x ∈ X, (a * x : ℤ)) = a ^ X.ncard * (∏ᶠ x ∈ X, (x : ℤ)) := s3
  exact ⟨s7, trivial⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.ProductOfMultiples
