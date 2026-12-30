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
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.MeanValue.MeanValue
public import Parley.Stdlib.Continuity.ContinuousOnPart
public import Parley.Stdlib.Derivatives.ContinuousRestricted
public import Parley.Stdlib.Derivatives.DerivativeLocalOn
public import Parley.Stdlib.Derivatives.DerivativeRealOn
public import Parley.Stdlib.Derivatives.DifferentiableOnPart
public import Parley.Stdlib.Derivatives.OpenIntervalOpen
public import Parley.Stdlib.Derivatives.OpenWithinClosed

/-! Written from proofs/wiedijk/liouville.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Liouville.MeanValueBound

lemma mean_value_bound (f : ℝ → ℝ) (hH2 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (f x - f c) < ε)))) (hH3 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (a : ℝ) (b : ℝ) (hH6 : a < b) (M : ℝ) (hH8 : ∀ t ∈ (Set.Icc a b : Set ℝ), abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t) ≤ M) :
    abs (f b - f a) ≤ M * (b - a) := by
  set! g : ℝ → ℝ := fun t : ℝ => f t with hD1
  -- 1. mun:interval-real
  have s1 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 2. mun:subset-self
  have s2 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 3. thm:continuous-on-part D := ℝ, E := [a, b], from H2, 1, 2
  have s3 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.univ : Set ℝ)) s2 (E := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using hH2))
  -- 4. D1
  have s4 : ∀ t ∈ (Set.Icc a b : Set ℝ), g t = f t := by simp (disch := omega) only [hD1, implies_true]
  -- 5. membership, from D1, H1
  have s5 : ∀ t ∈ (Set.Icc a b : Set ℝ), True := by intro t h_t; exact by trivial
  -- 6. mun:function-into, from 5
  have s6 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 7. mun:continuous-restricted D := ℝ, E := [a, b], from 1, 2, 3, 4, 6
  have s7 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Stdlib.Derivatives.ContinuousRestricted.continuous_restricted (D := (Set.univ : Set ℝ)) s2 (E := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) s4 s3)
  -- 8. mun:open-within-closed
  have s8 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
  -- 9. mun:open-interval-real
  have s9 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := a) (b := b))
  -- 10. mun:open-interval-open
  have s10 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := by exact (Parley.Stdlib.Derivatives.OpenIntervalOpen.open_interval_open (a := a) (b := b))
  -- 11. mun:differentiable-on-part D := ℝ, U := ℝ, S := (a, b), from H3, 2, 9
  have s11 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DifferentiableOnPart.differentiable_on_part (D := (Set.univ : Set ℝ)) s2 (f := f) (Set.mapsTo_univ _ _) (U := (Set.univ : Set ℝ)) s2 (S := (Set.Ioo a b : Set ℝ)) s9 (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using hH3))
  -- 12. D1
  have r194_1 : ∀ x ∈ (Set.Ioo a b : Set ℝ), x ∈ (Set.Icc a b : Set ℝ) := by intro x h_x; (exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) s8 h_x))
  have s12 : ∀ x ∈ (Set.Ioo a b : Set ℝ), g x = f x := by simp (disch := omega) only [hD1, implies_true]
  -- 13. thm:derivative-local-on D := ℝ, E := [a, b], U := (a, b), F := g, from 1, 2, 6, 8, 9, 10, 11, 12
  have s13a : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLocalOn.derivative_local_on (D := (Set.univ : Set ℝ)) s2 (E := (Set.Icc a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ)) s9 s8 s10 (f := f) (Set.mapsTo_univ _ _) (F := g) (Set.mapsTo_univ _ _) s12 s11).1
  have s13b : ∀ x ∈ (Set.Ioo a b : Set ℝ), (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x := by exact (Parley.Stdlib.Derivatives.DerivativeLocalOn.derivative_local_on (D := (Set.univ : Set ℝ)) s2 (E := (Set.Icc a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ)) s9 s8 s10 (f := f) (Set.mapsTo_univ _ _) (F := g) (Set.mapsTo_univ _ _) s12 s11).2
  -- 14. def:interval x := a
  have r201_1 : a ≤ a := by linarith
  have r201_2 : a ≤ b := by linarith only [hH6]
  have s14 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r201_1⟩, r201_2⟩
  -- 15. def:interval x := b
  have r206_1 : a ≤ b := by linarith only [hH6]
  have r206_2 : b ≤ b := by linarith
  have s15 : b ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := b) (a := a) (b := b))).mpr ⟨⟨by trivial, r206_1⟩, r206_2⟩
  -- 16. obtain c: thm:mean-value f := g, from H6, 6, 7, 13
  have r211_1 : 0 < b - a := by linarith only [hH6]
  have r211_2 : a ∈ (Set.Icc a b : Set ℝ) := by exact s14
  have r211_3 : b ∈ (Set.Icc a b : Set ℝ) := by exact s15
  obtain ⟨c, s16a, s16b⟩ := (Parley.Proofs.Wiedijk.MeanValue.MeanValue.mean_value (a := a) (b := b) hH6 (f := g) (Set.mapsTo_univ _ _) s7 s13a)
  -- 17. D1, from 14
  have s17 : g a = f a := by simp (disch := omega) only [hD1]
  -- 18. D1, from 15
  have s18 : g b = f b := by simp (disch := omega) only [hD1]
  -- 19. calculation
  have r223_1 : 0 < b - a := by linarith only [hH6]
  have r223_2 : a ∈ (Set.Icc a b : Set ℝ) := by exact s14
  have r223_3 : b ∈ (Set.Icc a b : Set ℝ) := by exact s15
  have s19 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c = (f b - f a) / (b - a) := by
    calc (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) c := by exact (s13b c s16a).symm
      _ = (g b - g a) / (b - a) := s16b
      _ = (f b - g a) / (b - a) := congrArg (fun t : ℝ => (t - g a) / (b - a)) s18
      _ = (f b - f a) / (b - a) := congrArg (fun t : ℝ => (f b - t) / (b - a)) s17
  -- 20. inequalities
  have s20 : b - a > 0 := by linarith only [hH6]
  -- 21. mun:derivative-real-on D := ℝ, U := ℝ, x := c, from H3, 2
  -- 22. algebra, from 19
  have r242_3 : b - a ≠ 0 := ne_of_gt (by linarith only [s20])
  have s22 : f b - f a = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c * (b - a) := by have hz1 : b - a ≠ 0 := r242_3; linear_combination (norm := (field)) (a - b) * s19
  -- 23. mun:in-subset, from 8, 16
  have s23 : c ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := c) s8 s16a)
  -- 24. instantiate t := c in H8, from 23
  have s24 : abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) ≤ M := by exact (hH8 c s23)
  -- 25. inequalities
  have s25 : b - a ≥ 0 := by linarith only [s20]
  -- 26. def:abs x := b − a, from 25
  have s26 : abs (b - a) = b - a := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := b - a)) s25
  -- 27. calculation
  have s27 : abs (f b - f a) = abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) * (b - a) := by
    calc abs (f b - f a) = abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c * (b - a)) := congrArg (fun t : ℝ => abs t) s22
      _ = abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) * abs (b - a) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) (y := b - a))
      _ = abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) * (b - a) := by (have hyp := congrArg (fun t : ℝ => abs ((fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) c) * t) s26; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 28. mun:multiply-le-nonneg x := |f′(c)|, y := M, c := b − a, from 24, 25
  have s28 : abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) * (b - a) ≤ M * (b - a) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c)) (y := M) (c := b - a) s24 s25)
  -- 29. transitivity, from 27, 28
  exact Eq.trans_le s27 s28

end Parley.Proofs.Wiedijk.Liouville.MeanValueBound
