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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/an-item-cited-at-a-derivative.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnItemCitedAtADerivative.TheLetterOfTheCitedSum

theorem the_letter_of_the_cited_sum (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (n : ℤ) (hH3 : 0 ≤ n) (c : ℝ) (a : ℤ → ℝ) (hH6 : ∀ t : ℝ, ∀ k : ℤ, k ∈ Finset.Icc 0 n → (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (t - c) ^ k.toNat = a k * (t - c) ^ k.toNat) :
    (∀ t : ℝ, (∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (t - c) ^ k.toNat : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (a k * (t - c) ^ k.toNat : ℝ))) := by
  -- 1. proof
  intro t
  -- 1.1. instantiate t := t in H6
  have s1_1 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (t - c) ^ k.toNat = a k * (t - c) ^ k.toNat := by intro k h_k; exact (hH6 t k h_k)
  -- 1.2. instantiate t := t in H7
  -- 1.3. mun:sum-termwise a := 0, b := n, from 1.1, 1.2
  exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (t - c) ^ k.toNat)) (u := (fun k : ℤ => a k * (t - c) ^ k.toNat)) (a := (0 : ℤ)) (b := n) s1_1)

end Parley.Tests.Elaborator.AnItemCitedAtADerivative.TheLetterOfTheCitedSum
