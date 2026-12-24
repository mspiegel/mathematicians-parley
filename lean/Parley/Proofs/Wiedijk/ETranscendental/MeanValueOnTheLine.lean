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
public import Parley.Items.Stdlib.Functions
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
  set g : ℝ → ℝ := fun x : ℝ => x with hD3
  -- 4. membership, from D3
  -- 5. mun:function-into, from 4
  -- 6. D3
  have s6 : ∀ x : ℝ, g x = x := by simp (disch := omega) only [hD3, implies_true]
  -- 7. proof
  have s7 : ∀ x : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - L) < ε)) := by
    intro x
    -- 7.1. instantiate x := x in H3
    have s7_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - d x) < ε)) := by exact (hH3 x)
    -- 7.2. def:differentiable-at L := d(x), from H2, 7.1
    exact ⟨d x, s7_1⟩
  -- 8. proof
  have s8 : ∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - 1) < ε)) := by
    intro x
    -- 8.1. mun:open-interval-real a := x − 1, b := x + 1
    have s8_1 : (Set.Ioo (x - 1) (x + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := x - 1) (b := x + 1))
    -- 8.2. thm:derivative-identity D := ℝ, r := 1, from 1, 5, 6, 8.1
    exact (Parley.Stdlib.Derivatives.DerivativeIdentity.derivative_identity (D := (Set.univ : Set ℝ)) s1 (h := g) (Set.mapsTo_univ _ _) (c := x) (r := (1 : ℝ)) (by norm_num) s8_1 (by simpa only [Set.mem_univ, forall_const] using s6))
  -- 9. proof
  have s9 : ∀ x : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - L) < ε)) := by
    intro x
    -- 9.1. instantiate x := x in line 8
    have s9_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - 1) < ε)) := by exact (s8 x)
    -- 9.2. def:differentiable-at f := g, L := 1, from 9.1
    exact ⟨(1 : ℝ), s9_1⟩
  -- 10. def:differentiable-on, from 7
  have s10 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := s7
  -- 11. def:differentiable-on f := g, from 9
  have s11 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := s9
  -- 12. thm:differentiable-on-continuous D := ℝ, from H1, 1, 10
  have s12 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (f x - f c) < ε))) := by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Derivatives.DifferentiableOnContinuous.differentiable_on_continuous (D := (Set.univ : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s10))
  -- 13. thm:differentiable-on-continuous D := ℝ, f := g, from 1, 5, 11
  have s13 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (g x - g c) < ε))) := by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Derivatives.DifferentiableOnContinuous.differentiable_on_continuous (D := (Set.univ : Set ℝ)) s1 (f := g) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s11))
  -- 14. thm:continuous-on-part D := ℝ, from H1, 1, 2, 12
  have s14 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.univ : Set ℝ)) s1 (E := (Set.Icc a b : Set ℝ)) s2 (f := f) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s12))
  -- 15. thm:continuous-on-part D := ℝ, f := g, from 1, 2, 5, 13
  have s15 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.univ : Set ℝ)) s1 (E := (Set.Icc a b : Set ℝ)) s2 (f := g) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s13))
  -- 16. mun:differentiable-on-part D := ℝ, U := ℝ, from H1, 1, 3, 10
  have s16 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DifferentiableOnPart.differentiable_on_part (D := (Set.univ : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (U := (Set.univ : Set ℝ)) s1 (S := (Set.Ioo a b : Set ℝ)) s3 (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s10))
  -- 17. mun:differentiable-on-part D := ℝ, f := g, U := ℝ, from 1, 3, 5, 11
  have s17 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DifferentiableOnPart.differentiable_on_part (D := (Set.univ : Set ℝ)) s1 (f := g) (Set.mapsTo_univ _ _) (U := (Set.univ : Set ℝ)) s1 (S := (Set.Ioo a b : Set ℝ)) s3 (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s11))
  -- 18. obtain ξ: thm:cauchy-mean-value D := ℝ, from H1, H6, 1, 2, 5, 14, 15, 16, 17
  obtain ⟨ξ, s18a, s18b⟩ := (Parley.Stdlib.Derivatives.CauchyMeanValue.cauchy_mean_value (D := (Set.univ : Set ℝ)) s1 (a := a) (b := b) hH6 s2 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) s14 s15 s16 s17)
  -- 19. instantiate x := ξ in H3
  have s19 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - d ξ) < ε)) := by exact (hH3 ξ)
  -- 20. instantiate x := ξ in line 8
  have s20 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((g x - g ξ) / (x - ξ) - 1) < ε)) := by exact (s8 ξ)
  -- 21. thm:derivative-value D := ℝ, from H1, H2, 1, 19
  have s21 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ = d ξ := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.univ : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (c := ξ) (L := d ξ) s19).2
  -- 22. thm:derivative-value D := ℝ, f := g, from 1, 5, 20
  have s22 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ = 1 := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.univ : Set ℝ)) s1 (f := g) (Set.mapsTo_univ _ _) (c := ξ) (L := (1 : ℝ)) s20).2
  -- 23. substitute g′(ξ) = 1 (line 22) into line 18
  have s23 : (f b - f a) * 1 = (g b - g a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ := Eq.subst (motive := (fun t : ℝ => (f b - f a) * t = (g b - g a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ)) s22 s18b
  -- 24. substitute f′(ξ) = d(ξ) (line 21) into line 23
  have s24 : (f b - f a) * 1 = (g b - g a) * d ξ := Eq.subst (motive := (fun t : ℝ => (f b - f a) * 1 = (g b - g a) * t)) s21 s23
  -- 25. algebra, from D3, 24
  have s25 : f b - f a = (b - a) * d ξ := by
    simp only [hD3] at s24
    push_cast at s24
    linear_combination (norm := ring_nf) s24
  -- 26. def:open-interval x := ξ, from 18
  have s26 : (True ∧ a < ξ) ∧ ξ < b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := a) (b := b))).mp s18a).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := a) (b := b))).mp s18a).2⟩
  -- 27. exhibit, from 25, 26
  exact ⟨ξ, ⟨⟨s26.1.2, s26.2⟩, s25⟩⟩

end Parley.Proofs.Wiedijk.ETranscendental.MeanValueOnTheLine
