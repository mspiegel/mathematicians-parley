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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.ContinuousRestricted
public import Parley.Stdlib.Derivatives.DerivativeLocal
public import Parley.Stdlib.Derivatives.DerivativeLocalOn
public import Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood
public import Parley.Stdlib.Derivatives.MeanValue
public import Parley.Stdlib.Derivatives.OpenIntervalOpen
public import Parley.Stdlib.Derivatives.OpenWithinClosed

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.MeanValueOnPart

theorem mean_value_on_part (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (a : ℝ) (b : ℝ) (hH4 : a < b) (hH5 : (Set.Icc a b : Set ℝ) ⊆ D) (f : ℝ → ℝ) (hH6 : Set.MapsTo f D (Set.univ : Set ℝ)) (hH7 : (Set.Icc a b : Set ℝ) ⊆ D ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (hH8 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (∃ ξ ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - (f b - f a) / (b - a)) < ε))) := by
  -- 1. mun:open-within-closed
  have s1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
  -- 2. mun:subset-transitive X := (a, b), Y := [a, b], Z := D, from H5, 1
  have s2 : (Set.Ioo a b : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (Z := D) s1 hH5)
  -- 3. mun:interval-real
  have s3 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  set! g : ℝ → ℝ := fun x : ℝ => f x with hD6
  -- 4. proof
  have s4 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by
    intro x hK1
    -- 4.1. mun:in-subset, from H5, K1
    have s4_1 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := x) hH5 hK1)
    -- 4.2. membership, from D6, K1
    exact trivial
  -- 5. mun:function-into, from 4
  have s5 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 6. D6
  have s6 : ∀ x ∈ (Set.Icc a b : Set ℝ), g x = f x := by simp (disch := omega) only [hD6, implies_true]
  -- 7. mun:continuous-restricted E := [a, b], from H1, H5, H7, 5, 6
  have s7 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Stdlib.Derivatives.ContinuousRestricted.continuous_restricted (D := D) hH1 (E := (Set.Icc a b : Set ℝ)) hH5 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) s6 hH7)
  -- 8. proof
  have s8 : ∀ x ∈ (Set.Ioo a b : Set ℝ), g x = f x := by
    intro x hK2
    -- 8.1. mun:in-subset, from K2, 1
    have s8_1 : x ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) s1 hK2)
    -- 8.2. instantiate x := x in line 6, from 8.1
    exact (s6 x s8_1)
  -- 9. mun:open-interval-open
  have s9 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := by exact (Parley.Stdlib.Derivatives.OpenIntervalOpen.open_interval_open (a := a) (b := b))
  -- 10. thm:derivative-local-on E := [a, b], U := (a, b), F := g, from H1, H8, 1, 2, 3, 5, 8, 9
  have s10 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLocalOn.derivative_local_on (D := D) hH1 (E := (Set.Icc a b : Set ℝ)) s3 (U := (Set.Ioo a b : Set ℝ)) s2 s1 s9 (f := f) (Set.mapsTo_univ _ _) (F := g) (Set.mapsTo_univ _ _) s8 hH8).1
  -- 11. inequalities
  have s11 : a ≤ b := by linarith only [hH4]
  -- 12. def:interval x := a
  have r5319_1 : a ≤ a := by linarith
  have r5319_2 : a ≤ b := by exact s11
  have s12 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r5319_1⟩, r5319_2⟩
  -- 13. def:interval x := b
  have r5324_1 : a ≤ b := by exact s11
  have r5324_2 : b ≤ b := by linarith
  have s13 : b ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := b) (a := a) (b := b))).mpr ⟨⟨by trivial, r5324_1⟩, r5324_2⟩
  -- 14. inequalities
  have s14 : b - a ≠ 0 := ne_of_gt (by linarith only [hH4])
  -- 15. obtain ξ: thm:mean-value f := g, from H4, 7, 10
  have r5336_1 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s5
  have r5336_2 : a ∈ (Set.Icc a b : Set ℝ) := by exact s12
  have r5336_3 : b ∈ (Set.Icc a b : Set ℝ) := by exact s13
  have r5336_4 : b - a ≠ 0 := by exact s14
  obtain ⟨ξ, s15a, s15b⟩ := (Parley.Stdlib.Derivatives.MeanValue.mean_value (a := a) (b := b) hH4 (f := g) (Set.mapsTo_univ _ _) s7 s10)
  -- 16. instantiate x := a in line 6, from 12
  have s16 : g a = f a := by exact (s6 a s12)
  -- 17. instantiate x := b in line 6, from 13
  have s17 : g b = f b := by exact (s6 b s13)
  -- 18. substitute
  have r5349_1 : a ∈ (Set.Icc a b : Set ℝ) := by exact s12
  have r5349_2 : b ∈ (Set.Icc a b : Set ℝ) := by exact s13
  have r5349_3 : b - a ≠ 0 := by exact s14
  have s18 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((g x - g ξ) / (x - ξ) - (f b - f a) / (b - a)) < ε)) := by
    have c1 : g b = f b := congrArg (fun t : ℝ => t) s17
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((g x - g ξ) / (x - ξ) - (f b - g a) / (b - a)) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((g x - g ξ) / (x - ξ) - (t - g a) / (b - a)) < ε)))) c1 s15b
    have c2 : g a = f a := congrArg (fun t : ℝ => t) s16
    have row2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((g x - g ξ) / (x - ξ) - (f b - f a) / (b - a)) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((g x - g ξ) / (x - ξ) - (f b - t) / (b - a)) < ε)))) c2 row1
    exact row2
  -- 19. obtain r: mun:inside-interval-neighbourhood c := ξ, from 15
  obtain ⟨r, ⟨s19a, s19b⟩⟩ := (Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood.inside_interval_neighbourhood (a := a) (b := b) (c := ξ) s15a)
  -- 20. proof
  have s20 : ∀ x ∈ (Set.Ioo (ξ - r) (ξ + r) : Set ℝ), x ∈ (Set.Icc a b : Set ℝ) ∩ D := by
    intro x hK3
    -- 20.1. mun:in-subset, from K3, 19
    have s20_1 : x ∈ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (ξ - r) (ξ + r) : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (u := x) s19b hK3)
    -- 20.2. mun:in-subset, from 1, 20.1
    have s20_2 : x ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) s1 s20_1)
    -- 20.3. mun:in-subset, from 2, 20.1
    have s20_3 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := D) (u := x) s2 s20_1)
    -- 20.4. def:intersection, from 20.2, 20.3
    exact ((Parley.Items.Stdlib.Sets.def_intersection (Y := (Set.Icc a b : Set ℝ)) (Z := D) (u := x))).mpr ⟨s20_2, s20_3⟩
  -- 21. def:subset, from 20
  have s21 : (Set.Ioo (ξ - r) (ξ + r) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∩ D := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (ξ - r) (ξ + r) : Set ℝ)) (Y := (Set.Icc a b : Set ℝ) ∩ D))).mpr s20
  -- 22. proof
  have s22 : ∀ x ∈ (Set.Ioo (ξ - r) (ξ + r) : Set ℝ), g x = f x := by
    intro x hK4
    -- 22.1. mun:in-subset, from K4, 19
    have s22_1 : x ∈ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (ξ - r) (ξ + r) : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (u := x) s19b hK4)
    -- 22.2. mun:in-subset, from 1, 22.1
    have s22_2 : x ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) s1 s22_1)
    -- 22.3. instantiate x := x in line 6, from 22.2
    exact (s6 x s22_2)
  -- 23. membership, from H6
  have r5393_1 : a ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := a) hH5 s12)
  -- 24. membership, from H6
  have r5397_1 : b ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := b) hH5 s13)
  -- 25. thm:derivative-local D := [a, b], E := D, f := g, g := f, c := ξ, L := (f(b) − f(a))/(b − a), from H1, 3, 5, 18, 19, 21, 22
  have r5401_2 : b - a ≠ 0 := by exact s14
  have s25 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - (f b - f a) / (b - a)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLocal.derivative_local (D := (Set.Icc a b : Set ℝ)) s3 (E := D) hH1 (f := g) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) (c := ξ) (L := (f b - f a) / (b - a)) (r := r) s19a s21 s22 s18)
  -- 26. exhibit, from 15, 25
  have r5406_1 : b - a ≠ 0 := by exact s14
  exact ⟨ξ, s15a, s25⟩

end Parley.Stdlib.Derivatives.MeanValueOnPart
