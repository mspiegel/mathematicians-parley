module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.ContinuousPlusLinear
public import Parley.Stdlib.Derivatives.DerivativePlusLinear
public import Parley.Stdlib.Derivatives.OpenWithinClosed
public import Parley.Stdlib.Derivatives.Rolle

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.MeanValue

theorem mean_value (a : ℝ) (b : ℝ) (hH3 : a < b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (hH6 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (∃ ξ ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - (f b - f a) / (b - a)) < ε))) := by
  -- 1. mun:interval-real
  have s1 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 2. inequalities
  have s2 : a ≤ b := by linarith only [hH3]
  -- 3. def:interval x := a
  have r3838_1 : a ≤ a := by linarith
  have r3838_2 : a ≤ b := by exact s2
  have s3 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r3838_1⟩, r3838_2⟩
  -- 4. def:interval x := b
  have r3843_1 : a ≤ b := by exact s2
  have r3843_2 : b ≤ b := by linarith
  have s4 : b ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := b) (a := a) (b := b))).mpr ⟨⟨by trivial, r3843_1⟩, r3843_2⟩
  -- 5. inequalities
  have s5 : b - a ≠ 0 := ne_of_gt (by linarith only [hH3])
  set m : ℝ := (f b - f a) / (b - a) with hD6
  set F : ℝ → ℝ := fun x : ℝ => f x + -m * x with hD7
  -- 6. membership, from D7
  have s6 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by intro x h_x; exact by trivial
  -- 7. mun:function-into, from 6
  have s7 : Set.MapsTo F (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := F) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 8. D7
  have s8 : ∀ x ∈ (Set.Icc a b : Set ℝ), F x = f x + -m * x := by simp (disch := omega) only [hD7, implies_true]
  -- 9. mun:continuous-plus-linear D := [a, b], g := F, m := −m, from H5, 1, 7, 8
  have s9 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε))) := by exact (Parley.Stdlib.Derivatives.ContinuousPlusLinear.continuous_plus_linear (D := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := F) (Set.mapsTo_univ _ _) (m := -m) s8 hH5)
  -- 10. D7, from 3
  have s10 : F a = f a + -m * a := by simp (disch := omega) only [hD7]
  -- 11. D7, from 4
  have s11 : F b = f b + -m * b := by simp (disch := omega) only [hD7]
  -- 12. calculation
  have r3882_3 : a ∈ (Set.Icc a b : Set ℝ) := by exact s3
  have r3882_4 : b ∈ (Set.Icc a b : Set ℝ) := by exact s4
  have s12 : F a = F b := by
    calc F a = f a + -m * a := s10
      _ = f b + -m * b := by
          simp only [hD6] at s10 s11 ⊢
          have hz1 : b - a ≠ 0 := s5; field
      _ = F b := s11.symm
  -- 13. mun:open-within-closed
  have s13 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
  -- 14. D3 U := (a, b), from H6
  have s14 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH6
  -- 15. proof
  have s15 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)) := by
    intro c hK1
    -- 15.1. mun:in-subset, from K1, 13
    have s15_1 : c ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := c) s13 hK1)
    -- 15.2. instantiate c := c in line 14, from K1
    have s15_2 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (s14 c hK1)
    -- 15.3. D2, from 15.2
    have s15_3 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := s15_2
    -- 15.4. obtain L from line 15.3
    obtain ⟨L, s15_4⟩ := s15_3
    -- 15.5. mun:derivative-plus-linear D := [a, b], g := F, K := L, m := −m, from 1, 7, 8, 15.1, 15.4
    have s15_5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - (L + -m)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativePlusLinear.derivative_plus_linear (D := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := F) (Set.mapsTo_univ _ _) (c := c) s15_1 (K := L) (m := -m) s8 s15_4)
    -- 15.6. D2 f := F, from 15.5
    exact ⟨L + -m, s15_5⟩
  -- 16. D3 f := F, U := (a, b), from 15
  have s16 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)) := s15
  -- 17. obtain ξ: thm:rolle f := F, from H3, 9, 12, 16
  have r3923_1 : Set.MapsTo F (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s7
  obtain ⟨ξ, s17a, s17b⟩ := (Parley.Stdlib.Derivatives.Rolle.rolle (a := a) (b := b) hH3 (f := F) (Set.mapsTo_univ _ _) s9 s16 s12)
  -- 18. mun:in-subset, from 13, 17
  have s18 : ξ ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := ξ) s13 s17a)
  -- 19. proof
  have s19 : ∀ x ∈ (Set.Icc a b : Set ℝ), f x = F x + m * x := by
    intro x hK2
    -- 19.1. D7, from K2
    have s19_1 : F x = f x + -m * x := by simp (disch := omega) only [hD7]
    -- 19.2. algebra, from 19.1
    linear_combination (-1) * s19_1
  -- 20. mun:derivative-plus-linear D := [a, b], f := F, g := f, c := ξ, K := 0, from H4, 1, 7, 17, 18, 19
  have s20 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - (0 + m)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativePlusLinear.derivative_plus_linear (D := (Set.Icc a b : Set ℝ)) s1 (f := F) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) (c := ξ) s18 (K := (0 : ℝ)) (m := m) s19 s17b)
  -- 21. substitute
  have r3944_1 : b - a ≠ 0 := by exact s5
  have s21 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - (f b - f a) / (b - a)) < ε)) := by
    have c1 : 0 + m = (f b - f a) / (b - a) := by (have h := congrArg (fun t : ℝ => 0 + t) hD6; push_cast [zero_add] at h ⊢; exact_mod_cast h)
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - (f b - f a) / (b - a)) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - t) < ε)))) c1 s20
    exact row1
  -- 22. exhibit, from 17, 21
  have r3951_1 : b - a ≠ 0 := by exact s5
  exact ⟨ξ, s17a, s21⟩

end Parley.Stdlib.Derivatives.MeanValue
