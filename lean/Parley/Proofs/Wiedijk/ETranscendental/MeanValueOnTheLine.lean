module

public import Reasoning
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ContinuousOnPart
public import Parley.Stdlib.Derivatives.CauchyMeanValue
public import Parley.Stdlib.Derivatives.DerivativeIdentity
public import Parley.Stdlib.Derivatives.DerivativeValue
public import Parley.Stdlib.Derivatives.DifferentiableOnContinuous
public import Parley.Stdlib.Derivatives.DifferentiableOnPart

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.MeanValueOnTheLine

lemma mean_value_on_the_line (f : ℝ → ℝ) (d : ℝ → ℝ) (hH3 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - d x) < ε))) (a : ℝ) (b : ℝ) (hH6 : a < b) :
    (∃ ξ : ℝ, (a < ξ ∧ ξ < b) ∧ f b - f a = (b - a) * d ξ) := by
  -- 1. mun:subset-self X := ℝ
  have s1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 2. mun:interval-real
  have s2 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 3. mun:open-interval-real
  have s3 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := a) (b := b))
  set! g : ℝ → ℝ := fun x : ℝ => x with hD3
  -- 4. D3
  have s4 : ∀ x : ℝ, g x = x := by simp (disch := omega) only [hD3, implies_true]
  -- 5. proof
  have s5 : ∀ x : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - L) < ε)) := by
    intro x
    -- 5.1. instantiate x := x in H3
    have s5_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - d x) < ε)) := by exact (hH3 x)
    -- 5.2. def:differentiable-at L := d(x), from H2, 5.1
    exact ⟨d x, s5_1⟩
  -- 6. proof
  have s6 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - 1) < ε)) := by
    intro x
    -- 6.1. mun:open-interval-real a := x − 1, b := x + 1
    have s6_1 : (Set.Ioo (x - 1) (x + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := x - 1) (b := x + 1))
    -- 6.2. thm:derivative-identity D := ℝ, r := 1, from 1, 4, 6.1
    exact (Parley.Stdlib.Derivatives.DerivativeIdentity.derivative_identity (D := (Set.univ : Set ℝ)) s1 (h := g) (Set.mapsTo_univ _ _) (c := x) (r := (1 : ℝ)) (by norm_num) s6_1 (by simpa only [Set.mem_univ, forall_const] using s4))
  -- 7. proof
  have s7 : ∀ x : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - L) < ε)) := by
    intro x
    -- 7.1. instantiate x := x in line 6
    have s7_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - 1) < ε)) := by exact (s6 x)
    -- 7.2. def:differentiable-at f := g, L := 1, from 7.1
    exact ⟨(1 : ℝ), s7_1⟩
  -- 8. def:differentiable-on, from 5
  have s8 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := s5
  -- 9. def:differentiable-on f := g, from 7
  have s9 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := s7
  -- 10. thm:differentiable-on-continuous D := ℝ, from 1, 8
  have s10 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (f x - f c) < ε))) := by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Derivatives.DifferentiableOnContinuous.differentiable_on_continuous (D := (Set.univ : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s8))
  -- 11. thm:differentiable-on-continuous D := ℝ, f := g, from 1, 9
  have s11 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (g x - g c) < ε))) := by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Derivatives.DifferentiableOnContinuous.differentiable_on_continuous (D := (Set.univ : Set ℝ)) s1 (f := g) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s9))
  -- 12. thm:continuous-on-part D := ℝ, from 1, 2, 10
  have s12 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.univ : Set ℝ)) s1 (E := (Set.Icc a b : Set ℝ)) s2 (f := f) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s10))
  -- 13. thm:continuous-on-part D := ℝ, f := g, from 1, 2, 11
  have s13 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.univ : Set ℝ)) s1 (E := (Set.Icc a b : Set ℝ)) s2 (f := g) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s11))
  -- 14. mun:differentiable-on-part D := ℝ, U := ℝ, from 1, 3, 8
  have s14 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DifferentiableOnPart.differentiable_on_part (D := (Set.univ : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (U := (Set.univ : Set ℝ)) s1 (S := (Set.Ioo a b : Set ℝ)) s3 (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s8))
  -- 15. mun:differentiable-on-part D := ℝ, f := g, U := ℝ, from 1, 3, 9
  have s15 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DifferentiableOnPart.differentiable_on_part (D := (Set.univ : Set ℝ)) s1 (f := g) (Set.mapsTo_univ _ _) (U := (Set.univ : Set ℝ)) s1 (S := (Set.Ioo a b : Set ℝ)) s3 (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s9))
  -- 16. obtain ξ: thm:cauchy-mean-value D := ℝ, from H6, 1, 2, 12, 13, 14, 15
  obtain ⟨ξ, s16a, s16b⟩ := (Parley.Stdlib.Derivatives.CauchyMeanValue.cauchy_mean_value (D := (Set.univ : Set ℝ)) s1 (a := a) (b := b) hH6 s2 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) s12 s13 s14 s15)
  -- 17. instantiate x := ξ in H3
  have s17 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - d ξ) < ε)) := by exact (hH3 ξ)
  -- 18. instantiate x := ξ in line 6
  have s18 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((g x - g ξ) / (x - ξ) - 1) < ε)) := by exact (s6 ξ)
  -- 19. thm:derivative-value D := ℝ, from H2, 1, 17
  have s19 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ = d ξ := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.univ : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (c := ξ) (L := d ξ) s17).2
  -- 20. thm:derivative-value D := ℝ, f := g, from 1, 18
  have s20 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ = 1 := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.univ : Set ℝ)) s1 (f := g) (Set.mapsTo_univ _ _) (c := ξ) (L := (1 : ℝ)) s18).2
  -- 21. substitute g′(ξ) = 1 (line 20) into line 16
  have s21 : (f b - f a) * 1 = (g b - g a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ := Eq.subst (motive := (fun t : ℝ => (f b - f a) * t = (g b - g a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ)) s20 s16b
  -- 22. substitute f′(ξ) = d(ξ) (line 19) into line 21
  have s22 : (f b - f a) * 1 = (g b - g a) * d ξ := Eq.subst (motive := (fun t : ℝ => (f b - f a) * 1 = (g b - g a) * t)) s19 s21
  -- 23. algebra, from D3, 22
  have s23 : f b - f a = (b - a) * d ξ := by
    simp only [hD3] at s22
    push_cast at s22
    linear_combination (norm := ring_nf) s22
  -- 24. def:open-interval x := ξ, from 16
  have s24 : (True ∧ a < ξ) ∧ ξ < b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := a) (b := b))).mp s16a).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := a) (b := b))).mp s16a).2⟩
  -- 25. exhibit, from 23, 24
  exact ⟨ξ, ⟨⟨s24.1.2, s24.2⟩, s23⟩⟩

end Parley.Proofs.Wiedijk.ETranscendental.MeanValueOnTheLine
