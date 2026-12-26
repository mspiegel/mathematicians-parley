module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeUnique
public import Parley.Stdlib.Derivatives.MeanValueOnPart

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.ZeroDerivativeEnds

theorem zero_derivative_ends (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (a : ℝ) (b : ℝ) (hH4 : a < b) (hH5 : (Set.Icc a b : Set ℝ) ⊆ D) (f : ℝ → ℝ) (hH6 : Set.MapsTo f D (Set.univ : Set ℝ)) (hH7 : (Set.Icc a b : Set ℝ) ⊆ D ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (hH8 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ D) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - 0) < ε))) :
    f a = f b := by
  -- 1. inequalities
  have s1 : a ≤ b := by linarith only [hH4]
  -- 2. def:interval x := a, from 1
  have r5692_1 : a ≤ a := by linarith
  have s2 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r5692_1⟩, s1⟩
  -- 3. def:interval x := b, from 1
  have r5696_1 : b ≤ b := by linarith
  have s3 : b ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := b) (a := a) (b := b))).mpr ⟨⟨by trivial, s1⟩, r5696_1⟩
  -- 4. membership, from H6
  have r5700_1 : a ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := a) hH5 s2)
  -- 5. membership, from H6
  have r5704_1 : b ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := b) hH5 s3)
  -- 6. inequalities
  have s6 : b - a ≠ 0 := ne_of_gt (by linarith only [hH4])
  -- 7. proof
  have s7 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ D) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - L) < ε)) := by
    intro x hK1
    -- 7.1. instantiate x := x in H8, from K1
    have s7_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ D) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - 0) < ε)) := by exact (hH8 x hK1)
    -- 7.2. D2 c := x, from 7.1
    exact ⟨(0 : ℝ), s7_1⟩
  -- 8. D3, from 7
  have s8 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := s7
  -- 9. obtain ξ: thm:mean-value-on-part, from H1, H4, H5, H7, 8
  have r5728_1 : b - a ≠ 0 := by exact s6
  obtain ⟨ξ, s9a, s9b⟩ := (Parley.Stdlib.Derivatives.MeanValueOnPart.mean_value_on_part (D := D) hH1 (a := a) (b := b) hH4 hH5 (f := f) (Set.mapsTo_univ _ _) hH7 s8)
  -- 10. instantiate x := ξ in H8, from 9
  have s10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - 0) < ε)) := by exact (hH8 ξ s9a)
  -- 11. membership, from 4, 5, 6
  -- 12. thm:derivative-unique c := ξ, L := (f(b) − f(a))/(b − a), M := 0, from H1, 9, 10, 11
  have r5738_1 : b - a ≠ 0 := by exact s6
  have s12 : (f b - f a) / (b - a) = 0 := by exact (Parley.Stdlib.Derivatives.DerivativeUnique.derivative_unique (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := ξ) (L := (f b - f a) / (b - a)) (M := (0 : ℝ)) s9b s10)
  -- 13. algebra, from 6, 12
  have hz1 : b - a ≠ 0 := s6; linear_combination (norm := (field)) (a - b) * s12

end Parley.Stdlib.Derivatives.ZeroDerivativeEnds
