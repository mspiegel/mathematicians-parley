module

public import Reasoning
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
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
public import Mathlib.Tactic.NormNum.Core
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
public import Parley.Stdlib.Continuity.ContinuousLinear
public import Parley.Stdlib.Continuity.ContinuousSum
public import Parley.Stdlib.Derivatives.DerivativePlusLinear
public import Parley.Stdlib.Derivatives.DerivativeValue
public import Parley.Stdlib.Derivatives.OpenWithinClosed
public import Parley.Stdlib.Derivatives.Rolle
public import Parley.Stdlib.Functions.FunctionSumType

/-! Written from proofs/wiedijk/mean-value.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.MeanValue.MeanValue

theorem mean_value (a : ℝ) (b : ℝ) (hH3 : a < b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (hH6 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (∃ c ∈ (Set.Ioo a b : Set ℝ), (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c = (f b - f a) / (b - a)) := by
  -- 1. mun:interval-real
  have s1 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 2. inequalities
  have s2 : a ≤ b := by linarith only [hH3]
  -- 3. def:interval x := a
  have r41_1 : a ≤ a := by linarith
  have r41_2 : a ≤ b := by exact s2
  have s3 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r41_1⟩, r41_2⟩
  -- 4. def:interval x := b
  have r46_1 : a ≤ b := by exact s2
  have r46_2 : b ≤ b := by linarith
  have s4 : b ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := b) (a := a) (b := b))).mpr ⟨⟨by trivial, r46_1⟩, r46_2⟩
  -- 5. inequalities
  have s5 : b - a ≠ 0 := ne_of_gt (by linarith only [hH3])
  set m : ℝ := (f b - f a) / (b - a) with hD1
  set h : ℝ → ℝ := (fun x : ℝ => -m * x + 0) with hD2
  -- 6. mun:function-into
  have s6 : Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := h) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 7. thm:continuous-linear D := [a, b], m := −m, b := 0, from D2, 1
  have s7 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (h x - h c) < ε))) := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    (have h := (Parley.Stdlib.Continuity.ContinuousLinear.continuous_linear (D := (Set.Icc a b : Set ℝ)) s1 (m := -m) (b := (0 : ℝ))); push_cast at h; exact h)
  -- 8. mun:function-sum-type X := [a, b], Y := [a, b], g := h, from H4, 1, 6
  have s8 : Set.MapsTo (f + h) ((Set.Icc a b : Set ℝ) ∩ (Set.Icc a b : Set ℝ)) (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Functions.FunctionSumType.function_sum_type (X := (Set.Icc a b : Set ℝ)) s1 (Y := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := h) (Set.mapsTo_univ _ _))
  -- 9. substitute
  have s9 : Set.MapsTo (f + h) (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by
    have c1 : (Set.Icc a b : Set ℝ) ∩ (Set.Icc a b : Set ℝ) = (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_intersection_self (Y := (Set.Icc a b : Set ℝ)))
    have row1 : Set.MapsTo (f + h) (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := Eq.subst (motive := (fun t : Set ℝ => Set.MapsTo (f + h) t (Set.univ : Set ℝ))) c1 s8
    exact row1
  -- 10. thm:continuous-sum D := [a, b], g := h, from H4, H5, 1, 6, 7
  have s10 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∩ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs ((f + h) x - (f + h) c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousSum.continuous_sum (D := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := h) (Set.mapsTo_univ _ _) hH5 s7)
  -- 11. proof
  have s11 : ∀ x ∈ (Set.Icc a b : Set ℝ), (f + h) x = f x + -m * x := by
    intro x hK1
    -- 11.1. calculation
    calc (f + h) x = f x + h x := by exact (Parley.Items.Stdlib.Functions.mun_function_sum_value (f := f) (g := h) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (x := x) hK1 hK1)
      _ = f x + -m * x := by simp (disch := omega) only [hD2]; push_cast; norm_num
  -- 12. calculation
  have s12 : (f + h) a = (f + h) b := by
    calc (f + h) a = f a + -m * a := by exact (s11 a s3)
      _ = f b + -m * b := by
          simp only [hD1] at s11 ⊢
          push_cast at s11
          have hz1 : b - a ≠ 0 := s5; field
      _ = (f + h) b := by exact (s11 b s4).symm
  -- 13. mun:open-within-closed
  have s13 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
  -- 14. def:differentiable-on U := (a, b), from H6
  have s14 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH6
  -- 15. proof
  have s15 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∩ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f + h) x - (f + h) c) / (x - c) - L) < ε)) := by
    intro c hK2
    -- 15.1. mun:in-subset, from K2, 13
    have s15_1 : c ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := c) s13 hK2)
    -- 15.2. instantiate c := c in line 14, from K2
    have s15_2 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (s14 c hK2)
    -- 15.3. def:differentiable-at, from 15.2
    have s15_3 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := s15_2
    -- 15.4. obtain L from line 15.3
    obtain ⟨L, s15_4⟩ := s15_3
    -- 15.5. mun:derivative-plus-linear D := [a, b], g := f + h, K := L, m := −m, from 1, 9, 11, 15.1, 15.4
    have s15_5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∩ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f + h) x - (f + h) c) / (x - c) - (L + -m)) < ε)) := by simpa only [Set.inter_self] using (Parley.Stdlib.Derivatives.DerivativePlusLinear.derivative_plus_linear (D := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := (f + h)) (Set.mapsTo_univ _ _) (c := c) s15_1 (K := L) (m := -m) s11 s15_4)
    -- 15.6. def:differentiable-at f := f + h, from 15.5
    exact ⟨L + -m, s15_5⟩
  -- 16. def:differentiable-on f := f + h, U := (a, b), from 15
  have s16 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∩ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f + h) x - (f + h) c) / (x - c) - L) < ε)) := s15
  -- 17. obtain ξ: thm:rolle f := f + h, from H3, 9, 10, 12, 16
  obtain ⟨ξ, s17a, s17b⟩ := (Parley.Stdlib.Derivatives.Rolle.rolle (a := a) (b := b) hH3 (f := (f + h)) (Set.mapsTo_univ _ _) (by simpa only [Set.inter_self] using s10) (by simpa only [Set.inter_self] using s16) s12)
  -- 18. mun:in-subset, from 13, 17
  have s18 : ξ ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := ξ) s13 s17a)
  -- 19. proof
  have s19 : ∀ x ∈ (Set.Icc a b : Set ℝ), f x = (f + h) x + m * x := by
    intro x hK3
    -- 19.1. instantiate x := x in line 11, from K3
    have s19_1 : (f + h) x = f x + -m * x := by exact (s11 x hK3)
    -- 19.2. algebra, from 19.1
    linear_combination (-1) * s19_1
  -- 20. mun:derivative-plus-linear D := [a, b], f := f + h, g := f, c := ξ, K := 0, from H4, 1, 9, 17, 18, 19
  have s20 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - (0 + m)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativePlusLinear.derivative_plus_linear (D := (Set.Icc a b : Set ℝ)) s1 (f := (f + h)) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) (c := ξ) s18 (K := (0 : ℝ)) (m := m) s19 s17b)
  -- 21. substitute
  have r152_1 : b - a ≠ 0 := by exact s5
  have s21 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - (f b - f a) / (b - a)) < ε)) := by
    have c1 : 0 + m = (f b - f a) / (b - a) := by (have h := congrArg (fun t : ℝ => 0 + t) hD1; push_cast [zero_add] at h ⊢; exact_mod_cast h)
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - (f b - f a) / (b - a)) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - t) < ε)))) c1 s20
    exact row1
  -- 22. thm:derivative-value D := [a, b], c := ξ, L := (f(b) − f(a))/(b − a), from H4, 1, 21
  have r159_1 : b - a ≠ 0 := by exact s5
  have s22 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ = (f b - f a) / (b - a) := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (c := ξ) (L := (f b - f a) / (b - a)) s21).2
  -- 23. exhibit, from 17, 22
  have r164_1 : b - a ≠ 0 := by exact s5
  exact ⟨ξ, s17a, s22⟩

end Parley.Proofs.Wiedijk.MeanValue.MeanValue
