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
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.CauchyMeanValue
public import Parley.Stdlib.Derivatives.DerivativeRealOn
public import Parley.Stdlib.Derivatives.DerivativeValue
public import Parley.Stdlib.Derivatives.DifferentiableOnPart
public import Parley.Stdlib.Derivatives.RolleOnPart

/-! Written from proofs/wiedijk/lhopital.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Lhopital.CauchyQuotient

theorem cauchy_quotient (E : Set ℝ) (hH1 : E ⊆ (Set.univ : Set ℝ)) (U : Set ℝ) (hH2 : U ⊆ E) (p : ℝ) (q : ℝ) (hH5 : p < q) (hH6 : (Set.Icc p q : Set ℝ) ⊆ E) (hH7 : (Set.Ioo p q : Set ℝ) ⊆ U) (F : ℝ → ℝ) (hH8 : Set.MapsTo F E (Set.univ : Set ℝ)) (G : ℝ → ℝ) (hH9 : Set.MapsTo G E (Set.univ : Set ℝ)) (hH10 : (Set.Icc p q : Set ℝ) ⊆ E ∧ (∀ c ∈ (Set.Icc p q : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc p q : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) (hH11 : (Set.Icc p q : Set ℝ) ⊆ E ∧ (∀ c ∈ (Set.Icc p q : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc p q : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε)))) (hH12 : ∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε))) (hH13 : ∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε))) (hH14 : ∀ t ∈ U, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) t ≠ 0) :
    G p ≠ G q ∧ (∃ ξ ∈ (Set.Ioo p q : Set ℝ), (F q - F p) / (G q - G p) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ) := by
  -- 1. mun:differentiable-on-part D := E, S := (p, q), f := F, from H1, H2, H7, H12
  have s1 : ∀ c ∈ (Set.Ioo p q : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DifferentiableOnPart.differentiable_on_part (D := E) hH1 (f := F) (Set.mapsTo_univ _ _) (U := U) hH2 (S := (Set.Ioo p q : Set ℝ)) hH7 hH12)
  -- 2. mun:differentiable-on-part D := E, S := (p, q), f := G, from H1, H2, H7, H13
  have s2 : ∀ c ∈ (Set.Ioo p q : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DifferentiableOnPart.differentiable_on_part (D := E) hH1 (f := G) (Set.mapsTo_univ _ _) (U := U) hH2 (S := (Set.Ioo p q : Set ℝ)) hH7 hH13)
  -- 3. contradiction
  have s3 : G p ≠ G q := by
    intro hS
    -- 3.1. obtain ξ: thm:rolle-on-part D := E, a := p, b := q, f := G, from H1, H5, H6, H11, S, 2
    obtain ⟨ξ, s3_1a, s3_1b⟩ := (Parley.Stdlib.Derivatives.RolleOnPart.rolle_on_part (D := E) hH1 (a := p) (b := q) hH5 hH6 (f := G) (Set.mapsTo_univ _ _) hH11 s2 hS)
    -- 3.2. mun:in-subset, from H7, 3.1
    have s3_2 : ξ ∈ U := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo p q : Set ℝ)) (Y := U) (u := ξ) hH7 s3_1a)
    -- 3.3. thm:derivative-value D := E, f := G, c := ξ, L := 0, from H1, 3.1
    have s3_3 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ = 0 := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := E) hH1 (f := G) (Set.mapsTo_univ _ _) (c := ξ) (L := (0 : ℝ)) s3_1b).2
    -- 3.4. instantiate t := ξ in H14, from 3.2
    have s3_4 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := by exact (hH14 ξ s3_2)
    exact s3_4 s3_3
  -- 4. obtain ξ: thm:cauchy-mean-value D := E, a := p, b := q, f := F, g := G, from H1, H5, H6, H10, H11, 1, 2
  obtain ⟨ξ, s4a, s4b⟩ := (Parley.Stdlib.Derivatives.CauchyMeanValue.cauchy_mean_value (D := E) hH1 (a := p) (b := q) hH5 hH6 (f := F) (Set.mapsTo_univ _ _) (g := G) (Set.mapsTo_univ _ _) hH10 hH11 s1 s2)
  -- 5. mun:in-subset, from H7, 4
  have s5 : ξ ∈ U := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo p q : Set ℝ)) (Y := U) (u := ξ) hH7 s4a)
  -- 6. instantiate t := ξ in H14, from 5
  have s6 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := by exact (hH14 ξ s5)
  -- 7. def:interval a := p, b := q, x := p
  have r88_1 : p ≤ p := by linarith
  have r88_2 : p ≤ q := by linarith only [hH5]
  have s7 : p ∈ (Set.Icc p q : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := p) (a := p) (b := q))).mpr ⟨⟨by trivial, r88_1⟩, r88_2⟩
  -- 8. def:interval a := p, b := q, x := q
  have r93_1 : p ≤ q := by linarith only [hH5]
  have r93_2 : q ≤ q := by linarith
  have s8 : q ∈ (Set.Icc p q : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := q) (a := p) (b := q))).mpr ⟨⟨by trivial, r93_1⟩, r93_2⟩
  -- 9. mun:in-subset, from H6, 7
  have s9 : p ∈ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc p q : Set ℝ)) (Y := E) (u := p) hH6 s7)
  -- 10. mun:in-subset, from H6, 8
  have s10 : q ∈ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc p q : Set ℝ)) (Y := E) (u := q) hH6 s8)
  -- 11. algebra, from 4
  have r104_5 : G q - G p ≠ 0 := by intro hyp; exact s3 (by linear_combination (-1) * hyp)
  have r104_8 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := by exact s6
  have s11 : (F q - F p) / (G q - G p) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by have hz1 : G q - G p ≠ 0 := r104_5; have hz2 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := r104_8; linear_combination (norm := (field)) ((1) / ((G q - G p) * ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ))) * s4b
  -- 12. exhibit, from 3, 4, 11
  have r115_1 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := by exact s6
  have s12 : ∃ ξ ∈ (Set.Ioo p q : Set ℝ), (F q - F p) / (G q - G p) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := ⟨ξ, s4a, s11⟩
  -- 13. join 3, 12
  have s13a : G p ≠ G q := s3
  have s13b : ∃ ξ ∈ (Set.Ioo p q : Set ℝ), (F q - F p) / (G q - G p) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := s12
  exact ⟨s13a, s13b⟩

end Parley.Proofs.Wiedijk.Lhopital.CauchyQuotient
