module

public import Reasoning
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Taylor.ContinuousWhereDifferentiable
public import Parley.Stdlib.Derivatives.DerivativeDifference
public import Parley.Stdlib.Derivatives.DerivativeReal
public import Parley.Stdlib.Derivatives.DerivativeUnique
public import Parley.Stdlib.Derivatives.OpenWithinClosed
public import Parley.Stdlib.Derivatives.RolleOnPart
public import Parley.Stdlib.Functions.FunctionDifferenceType

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.EqualSlopesInside

theorem equal_slopes_inside (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (u : ℝ) (v : ℝ) (hH6 : u < v) (hH7 : (Set.Icc u v : Set ℝ) ⊆ D) (hH8 : ∀ t ∈ (Set.Icc u v : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))) (hH9 : ∀ t : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))) (hH10 : f u = g u) (hH11 : f v = g v) :
    (∃ ξ ∈ (Set.Ioo u v : Set ℝ), (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ) := by
  -- 1. mun:subset-self X := ℝ
  have s1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 2. mun:function-difference-type X := D, Y := ℝ, from H1, H2, H3, 1
  have s2 : Set.MapsTo (f - g) (D ∩ (Set.univ : Set ℝ)) (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Functions.FunctionDifferenceType.function_difference_type (X := D) hH1 (Y := (Set.univ : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _))
  -- 3. calculation
  have s3 : D ∩ (Set.univ : Set ℝ) = D := by
    calc D ∩ (Set.univ : Set ℝ) = (Set.univ : Set ℝ) ∩ D := by exact (Parley.Items.Stdlib.Sets.mun_intersection_commutes (Y := D) (Z := (Set.univ : Set ℝ)))
      _ = D := by exact (Parley.Items.Stdlib.Sets.mun_intersection_of_part (X := (Set.univ : Set ℝ)) (Y := D) hH1)
  -- 4. substitute D ∩ ℝ = D (line 3) into line 2
  have s4 : Set.MapsTo (f - g) D (Set.univ : Set ℝ) := Eq.subst (motive := (fun t : Set ℝ => Set.MapsTo (f - g) t (Set.univ : Set ℝ))) s3 s2
  -- 5. proof
  have s5 : ∀ t ∈ (Set.Icc u v : Set ℝ), (True ∧ True) ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D ∩ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((f - g) x - (f - g) t) / (x - t) - ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) t)) < ε))) := by
    intro t hK1
    -- 5.1. instantiate t := t in H8, from K1
    have s5_1 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε)) := by exact (hH8 t hK1)
    -- 5.2. instantiate t := t in H9
    have s5_2 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε)) := by exact (hH9 t)
    -- 5.3. thm:derivative-real c := t, from H1, 5.1
    have s5_3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeReal.derivative_real (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := t) s5_1).2
    -- 5.4. thm:derivative-real D := ℝ, f := g, c := t, from H3, 1, 5.2
    have s5_4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) t) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeReal.derivative_real (D := (Set.univ : Set ℝ)) s1 (f := g) (Set.mapsTo_univ _ _) (c := t) s5_2).2
    -- 5.5. thm:derivative-difference E := ℝ, L := f′(t), M := g′(t), c := t, from H1, H2, H3, 1, 5.3, 5.4
    have s5_5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D ∩ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((f - g) x - (f - g) t) / (x - t) - ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) t)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeDifference.derivative_difference (D := D) hH1 (E := (Set.univ : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) (c := t) (L := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t) (M := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) t) s5_3 s5_4)
    -- 5.6. join 5.3, 5.4, 5.5
    exact ⟨⟨trivial, trivial⟩, s5_5⟩
  -- 6. proof
  have s6 : ∀ t ∈ (Set.Icc u v : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D ∩ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((f - g) x - (f - g) t) / (x - t) - L) < ε)) := by
    intro t hK2
    -- 6.1. instantiate t := t in line 5, from K2
    have s6_1 : (True ∧ True) ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D ∩ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((f - g) x - (f - g) t) / (x - t) - ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) t)) < ε))) := by exact (s5 t hK2)
    -- 6.2. def:differentiable-at f := f − g, c := t, from 6.1
    exact ⟨(fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) t - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) t, s6_1.2⟩
  -- 7. def:differentiable-on f := f − g, U := [u, v], from 6
  have s7 : ∀ c ∈ (Set.Icc u v : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f - g) x - (f - g) c) / (x - c) - L) < ε)) := s6
  -- 8. thm:continuous-where-differentiable f := f − g, E := [u, v], from H1, H7, 4, 7
  have s8 : (Set.Icc u v : Set ℝ) ⊆ D ∩ (Set.univ : Set ℝ) ∧ (∀ c ∈ (Set.Icc u v : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc u v : Set ℝ), abs (x - c) < δ → abs ((f - g) x - (f - g) c) < ε))) := by simpa only [Set.inter_univ] using (Parley.Proofs.Wiedijk.Taylor.ContinuousWhereDifferentiable.continuous_where_differentiable (D := D) hH1 (f := (f - g)) (Set.mapsTo_univ _ _) (E := (Set.Icc u v : Set ℝ)) hH7 (by simpa only [Set.inter_univ] using s7))
  -- 9. mun:open-within-closed a := u, b := v
  have s9 : (Set.Ioo u v : Set ℝ) ⊆ (Set.Icc u v : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := u) (b := v))
  -- 10. proof
  have s10 : ∀ t ∈ (Set.Ioo u v : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D ∩ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((f - g) x - (f - g) t) / (x - t) - L) < ε)) := by
    intro t hK3
    -- 10.1. mun:in-subset, from K3, 9
    have s10_1 : t ∈ (Set.Icc u v : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo u v : Set ℝ)) (Y := (Set.Icc u v : Set ℝ)) (u := t) s9 hK3)
    -- 10.2. instantiate t := t in line 6, from 10.1
    exact (s6 t s10_1)
  -- 11. def:differentiable-on f := f − g, U := (u, v), from 10
  have s11 : ∀ c ∈ (Set.Ioo u v : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f - g) x - (f - g) c) / (x - c) - L) < ε)) := s10
  -- 12. inequalities
  have s12 : u ≤ v := by linarith only [hH6]
  -- 13. def:interval x := u, a := u, b := v
  have r219_1 : u ≤ u := by linarith
  have r219_2 : u ≤ v := by exact s12
  have s13 : u ∈ (Set.Icc u v : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := u) (b := v))).mpr ⟨⟨by trivial, r219_1⟩, r219_2⟩
  -- 14. def:interval x := v, a := u, b := v
  have r224_1 : u ≤ v := by exact s12
  have r224_2 : v ≤ v := by linarith
  have s14 : v ∈ (Set.Icc u v : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := v) (a := u) (b := v))).mpr ⟨⟨by trivial, r224_1⟩, r224_2⟩
  -- 15. mun:in-subset, from H7, 13
  have s15 : u ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc u v : Set ℝ)) (Y := D) (u := u) hH7 s13)
  -- 16. mun:in-subset, from H7, 14
  have s16 : v ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc u v : Set ℝ)) (Y := D) (u := v) hH7 s14)
  -- 17. calculation
  have s17 : (f - g) u = (f - g) v := by
    calc (f - g) u = f u - g u := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := D) (Y := (Set.univ : Set ℝ)) (x := u) s15 (Set.mem_univ _))
      _ = 0 := by linear_combination hH10
      _ = f v - g v := by linear_combination (-1) * hH11
      _ = (f - g) v := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := D) (Y := (Set.univ : Set ℝ)) (x := v) s16 (Set.mem_univ _)).symm
  -- 18. obtain ξ: thm:rolle-on-part f := f − g, a := u, b := v, from H1, H6, H7, 4, 8, 11, 17
  obtain ⟨ξ, s18a, s18b⟩ := (Parley.Stdlib.Derivatives.RolleOnPart.rolle_on_part (D := D) hH1 (a := u) (b := v) hH6 hH7 (f := (f - g)) (Set.mapsTo_univ _ _) (by simpa only [Set.inter_univ] using s8) (by simpa only [Set.inter_univ] using s11) s17)
  -- 19. mun:in-subset, from 9, 18
  have s19 : ξ ∈ (Set.Icc u v : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo u v : Set ℝ)) (Y := (Set.Icc u v : Set ℝ)) (u := ξ) s9 s18a)
  -- 20. instantiate t := ξ in line 5, from 19
  have s20 : (True ∧ True) ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D ∩ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs (((f - g) x - (f - g) ξ) / (x - ξ) - ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ)) < ε))) := by exact (s5 ξ s19)
  -- 21. thm:derivative-unique f := f − g, L := f′(ξ) − g′(ξ), M := 0, c := ξ, from H1, 4, 18, 20
  have s21 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ = 0 := by exact (Parley.Stdlib.Derivatives.DerivativeUnique.derivative_unique (D := D) hH1 (f := (f - g)) (Set.mapsTo_univ _ _) (c := ξ) (L := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ) (M := (0 : ℝ)) (by simpa only [Set.inter_univ] using s20.2) s18b)
  -- 22. algebra, from 21
  have s22 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ := by linear_combination (norm := (field)) s21
  -- 23. exhibit, from 18, 22
  exact ⟨ξ, s18a, s22⟩

end Parley.Proofs.Wiedijk.Taylor.EqualSlopesInside
