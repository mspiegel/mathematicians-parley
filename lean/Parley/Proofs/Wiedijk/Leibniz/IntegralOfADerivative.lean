module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralWithinADomain
public import Parley.Stdlib.Continuity.ContinuousOnPart
public import Parley.Stdlib.Derivatives.DifferentiableOnContinuous

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.IntegralOfADerivative

lemma integral_of_a_derivative (f : ℝ → ℝ) (hH2 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (f x - f c) < ε)))) (F : ℝ → ℝ) (hH4 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - f x) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → ((x 0 = 0 ∧ x n = 1) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - (F 1 - F 0)) < ε))))) := by
  -- 1. mun:subset-self X := ℝ
  have s1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 2. mun:interval-real
  have s2 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := (1 : ℝ)))
  -- 3. proof
  have s3 : ∀ x : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - L) < ε)) := by
    intro x
    -- 3.1. instantiate x := x in H4
    have s3_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - f x) < ε)) := by exact (hH4 x)
    -- 3.2. exhibit, from 3.1
    have s3_2 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - L) < ε)) := ⟨f x, s3_1⟩
    -- 3.3. def:differentiable-at f := F, c := x, from 3.2
    exact s3_2
  -- 4. def:differentiable-on f := F, U := ℝ, from 3
  have s4 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)) := s3
  -- 5. thm:differentiable-on-continuous D := ℝ, f := F, from 1, 4
  have s5 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (F x - F c) < ε))) := by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Derivatives.DifferentiableOnContinuous.differentiable_on_continuous (D := (Set.univ : Set ℝ)) s1 (f := F) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s4))
  -- 6. thm:continuous-on-part D := ℝ, f := F, from 1, 2, 5
  have s6 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.univ : Set ℝ)) s1 (E := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s2 (f := F) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s5))
  -- 7. thm:continuous-on-part D := ℝ, from H2, 1, 2
  have s7 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.univ : Set ℝ)) s1 (E := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s2 (f := f) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using hH2))
  -- 8. proof
  have s8 : ∀ x ∈ (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - f x) < ε)) := by
    intro x hK2
    -- 8.1. instantiate x := x in H4
    exact (hH4 x)
  -- 9. lem:integral-within-a-domain a := 0, b := 1, D := ℝ, from 1, 2, 6, 7, 8
  exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntegralWithinADomain.integral_within_a_domain (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) (D := (Set.univ : Set ℝ)) s1 s2 (f := f) (Set.mapsTo_univ _ _) s7 (F := F) (Set.mapsTo_univ _ _) s6 s8)

end Parley.Proofs.Wiedijk.Leibniz.IntegralOfADerivative
