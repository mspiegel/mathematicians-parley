module

public import Counting
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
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
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Taylor.DifferentiableWhereALaterDerivativeIs
public import Parley.Proofs.Wiedijk.Taylor.TaylorForEachDegree

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.Taylor

theorem taylor (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (n : ℤ) (hH3 : 0 ≤ n) (a : ℝ) (b : ℝ) (hH6 : (Set.Ioo a b : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).2) (c : ℝ) (hH7 : c ∈ (Set.Ioo a b : Set ℝ)) (x : ℝ) (hH8 : x ∈ (Set.Ioo a b : Set ℝ)) (hH9 : x ≠ c) (P : ℝ → ℝ) (hH11 : P = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ))) :
    (∃ ξ ∈ (Set.Ioo a b : Set ℝ), (c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c) ∧ f x = P x + (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).1 ξ / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat) := by
  -- 1. mun:in-subset, from H6, H8
  have s1 : x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).2 := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).2) (u := x) hH6 hH8)
  -- 2. thm:differentiable-where-a-later-derivative-is, from H1, H2, 1
  have s2 : x ∈ D := by exact (Parley.Proofs.Wiedijk.Taylor.DifferentiableWhereALaterDerivativeIs.differentiable_where_a_later_derivative_is (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (n := n) hH3 (t := x) s1).1
  -- 3. membership, from H2, 2
  -- 4. membership, from H10
  -- 5. algebra, from H9
  have s5 : x - c ≠ 0 := by intro h; exact hH9 (by linear_combination h)
  -- 6. mun:power-nonzero, from 5
  have s6 : (x - c) ^ (n + 1).toNat ≠ 0 := by (have h := (Parley.Items.Stdlib.Numbers.mun_power_nonzero (a := x - c) s5 (m := n + 1)); simp only [parley_zpow_toNat (n := n + 1) (h := add_nonneg (hH3) (by norm_num))] at h ⊢; exact_mod_cast h)
  set K : ℝ := (f x - P x) * (LeanBridges.Counting.factorial (n + 1) : ℝ) / (x - c) ^ (n + 1).toNat with hD1
  -- 7. calculation
  have r1432_3 : (x - c) ^ (n + 1).toNat ≠ 0 := by exact s6
  have s7 : f x = P x + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat := by
    calc f x = P x + (f x - P x) * (LeanBridges.Counting.factorial (n + 1) : ℝ) / (x - c) ^ (n + 1).toNat / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat := by have hz1 : (x - c) ^ (n + 1).toNat ≠ 0 := r1432_3; have hz2 : (LeanBridges.Counting.factorial (n + 1) : ℝ) ≠ 0 := (by positivity); field
      _ = P x + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat := by simp (disch := omega) only [hD1]
  -- 8. substitute P = the Taylor polynomial of f of degree n at c (H11) into line 7
  have s8 : f x = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) x + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat := Eq.subst (motive := (fun t : ℝ → ℝ => f x = t x + K / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat)) hH11 s7
  -- 9. thm:taylor-for-each-degree, from H7
  have s9 : ∀ m : ℤ, 0 ≤ m → (∀ D ∈ 𝒫 (Set.univ : Set ℝ), ∀ g : ℝ → ℝ, Set.MapsTo g D (Set.univ : Set ℝ) → (∀ z ∈ (Set.Ioo a b : Set ℝ), ((Set.Ioo a b : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (m + 1)).2 ∧ z ≠ c) ∧ g z = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) m, ((Parley.Items.Stdlib.Derivatives.nthDerivative g D k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) z + K / (LeanBridges.Counting.factorial (m + 1) : ℝ) * (z - c) ^ (m + 1).toNat → (∃ ξ ∈ (Set.Ioo a b : Set ℝ), (c < ξ ∧ ξ < z ∨ z < ξ ∧ ξ < c) ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative g D (m + 1)).1 ξ = K))) := by exact (Parley.Proofs.Wiedijk.Taylor.TaylorForEachDegree.taylor_for_each_degree (a := a) (b := b) (c := c) hH7 (K := K))
  -- 10. instantiate m := n, D := D, g := f, z := x in line 9, from H1, H2, H6, H8, H9, 8
  have s10 : ∃ ξ ∈ (Set.Ioo a b : Set ℝ), (c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c) ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).1 ξ = K := by exact (s9 n hH3 D hH1 f (Set.mapsTo_univ _ _) x hH8 ⟨⟨hH6, hH9⟩, s8⟩)
  -- 11. obtain ξ from line 10
  obtain ⟨ξ, s11a, ⟨s11b, s11c⟩⟩ := s10
  -- 12. substitute f⁽ⁿ⁺¹⁾(ξ) = K (line 11) into line 7
  have s12 : f x = P x + (Parley.Items.Stdlib.Derivatives.nthDerivative f D (n + 1)).1 ξ / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat := Eq.subst (motive := (fun t : ℝ => f x = P x + t / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat)) s11c.symm s7
  -- 13. exhibit, from 11, 12
  exact ⟨ξ, s11a, ⟨s11b, s12⟩⟩

end Parley.Proofs.Wiedijk.Taylor.Taylor
