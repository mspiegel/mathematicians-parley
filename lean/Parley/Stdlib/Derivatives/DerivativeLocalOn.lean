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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeLocal
public import Parley.Stdlib.Derivatives.DerivativeReal
public import Parley.Stdlib.Derivatives.DerivativeRealOn
public import Parley.Stdlib.Derivatives.DerivativeValue

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeLocalOn

theorem derivative_local_on (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (U : Set ℝ) (hH3 : U ⊆ D) (hH4 : U ⊆ E) (hH5 : U ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U)) (f : ℝ → ℝ) (hH6 : Set.MapsTo f D (Set.univ : Set ℝ)) (F : ℝ → ℝ) (hH7 : Set.MapsTo F E (Set.univ : Set ℝ)) (hH8 : ∀ x ∈ U, F x = f x) (hH9 : ∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε))) ∧ (∀ x ∈ U, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x) := by
  -- 1. def:open, from H5
  have s1 : ∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U := hH5.2
  -- 2. D3, from H9
  have s2 : ∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH9
  -- 3. proof
  have s3 : ∀ t ∈ U, t ∈ D ∩ E := by
    intro t hK1
    -- 3.1. mun:in-subset, from H3, K1
    have s3_1 : t ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := U) (Y := D) (u := t) hH3 hK1)
    -- 3.2. mun:in-subset, from H4, K1
    have s3_2 : t ∈ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := U) (Y := E) (u := t) hH4 hK1)
    -- 3.3. def:intersection, from 3.1, 3.2
    exact ((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := t))).mpr ⟨s3_1, s3_2⟩
  -- 4. proof
  have s4 : ∀ c ∈ U, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε)) := by
    intro c hK2
    -- 4.1. instantiate c := c in line 2, from K2
    have s4_1 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (s2 c hK2)
    -- 4.2. mun:in-subset, from H3, K2
    have s4_2 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := U) (Y := D) (u := c) hH3 hK2)
    -- 4.3. mun:in-subset, from H1, 4.2
    -- 4.4. thm:derivative-real, from H1, 4.1, 4.3
    have s4_4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeReal.derivative_real (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) s4_1).2
    -- 4.5. instantiate x := c in line 1, from K2
    have s4_5 : ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ U := by exact (s1 c hK2)
    -- 4.6. obtain r from line 4.5
    obtain ⟨r, ⟨s4_6a, s4_6b⟩⟩ := s4_5
    -- 4.7. mun:subset-transitive, from 4.6
    have r3405_1 : U ⊆ D ∩ E := ((Parley.Items.Stdlib.Sets.def_subset (X := U) (Y := D ∩ E))).mpr s3
    have s4_7 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D ∩ E := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (c - r) (c + r) : Set ℝ)) (Y := U) (Z := D ∩ E) s4_6b r3405_1)
    -- 4.8. proof
    have s4_8 : ∀ x ∈ (Set.Ioo (c - r) (c + r) : Set ℝ), f x = F x := by
      intro x hK3
      -- 4.8.1. mun:in-subset, from K3, 4.6
      have s4_8_1 : x ∈ U := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - r) (c + r) : Set ℝ)) (Y := U) (u := x) s4_6b hK3)
      -- 4.8.2. instantiate x := x in H8, from 4.8.1
      have s4_8_2 : F x = f x := by exact (hH8 x s4_8_1)
      -- 4.8.3. restate 4.8.2
      exact s4_8_2.symm
    -- 4.9. thm:derivative-local g := F, L := f′(c), from H1, H2, H6, H7, 4.3, 4.4, 4.6, 4.7, 4.8
    exact (Parley.Stdlib.Derivatives.DerivativeLocal.derivative_local (D := D) hH1 (E := E) hH2 (f := f) (Set.mapsTo_univ _ _) (g := F) (Set.mapsTo_univ _ _) (c := c) (L := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) (r := r) s4_6a s4_7 s4_8 s4_4)
  -- 5. proof
  have s5 : ∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)) := by
    intro c hK4
    -- 5.1. instantiate c := c in line 4, from K4
    have s5_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε)) := by exact (s4 c hK4)
    -- 5.2. mun:derivative-real-on x := c, from H1, H3, H6, H9, K4
    -- 5.3. D2 f := F, from 5.1, 5.2
    exact ⟨(fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c, s5_1⟩
  -- 6. D3 f := F, from 5
  have s6 : ∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)) := s5
  -- 7. proof
  have s7 : ∀ x ∈ U, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x := by
    intro x hK5
    -- 7.1. instantiate c := x in line 4, from K5
    have s7_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ E) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x) < ε)) := by exact (s4 x hK5)
    -- 7.2. mun:subset-transitive, from H1, H3
    have s7_2 : U ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := U) (Y := D) (Z := (Set.univ : Set ℝ)) hH3 hH1)
    -- 7.3. mun:derivative-real-on, from H1, H3, H6, H9, K5
    -- 7.4. mun:in-subset, from K5, 7.2
    -- 7.5. thm:derivative-value D := E, f := F, c := x, L := f′(x), from H2, H7, 7.1, 7.3, 7.4
    exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := E) hH2 (f := F) (Set.mapsTo_univ _ _) (c := x) (L := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x) s7_1).2
  -- 8. join 6, 7
  have s8a : ∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)) := s6
  have s8b : ∀ x ∈ U, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x := s7
  exact ⟨s8a, s8b⟩

end Parley.Stdlib.Derivatives.DerivativeLocalOn
