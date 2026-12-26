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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Lhopital.CauchyQuotient
public import Parley.Stdlib.Continuity.ContinuousOnPart
public import Parley.Stdlib.Derivatives.DerivativeRealOn
public import Parley.Stdlib.Derivatives.OpenWithinClosed

/-! Written from proofs/wiedijk/lhopital.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Lhopital.QuotientTwoPoints

lemma quotient_two_points (a : ℝ) (b : ℝ) (u : ℝ) (hH3 : u ∈ (Set.Ioo a b : Set ℝ)) (v : ℝ) (hH4 : v ∈ (Set.Ioo a b : Set ℝ)) (hH5 : v ≠ u) (F : ℝ → ℝ) (hH6 : Set.MapsTo F (Set.Ioo a b : Set ℝ) (Set.univ : Set ℝ)) (G : ℝ → ℝ) (hH7 : Set.MapsTo G (Set.Ioo a b : Set ℝ) (Set.univ : Set ℝ)) (hH8 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) ∧ (∀ c ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) (hH9 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) ∧ (∀ c ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε)))) (hH10 : ∀ c ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε))) (hH11 : ∀ c ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε))) (hH12 : ∀ t ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ), (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) t ≠ 0) :
    G u ≠ G v ∧ (∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ), abs (ξ - u) < abs (v - u) ∧ (F v - F u) / (G v - G u) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ) := by
  -- 1. mun:open-interval-real
  have s1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := a) (b := b))
  -- 2. mun:difference-subset
  have s2 : (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := (Set.Ioo a b : Set ℝ)) (Y := ({u} : Set ℝ)))
  -- 3. mun:unequal-cases x := v, y := u, from H5
  have s3 : v < u ∨ u < v := by exact ((Parley.Items.Stdlib.Numbers.mun_unequal_cases (x := v) (y := u))).mp hH5
  -- 4. cases, from 3
  have s4a_all : G u ≠ G v ∧ (∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ), abs (ξ - u) < abs (v - u) ∧ (F v - F u) / (G v - G u) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ) := by
    rcases s3 with hC1 | hC2
    · skip
      -- 4.1. mun:closed-within-open p := v, q := u, from H3, H4
      have s4_1 : (Set.Icc v u : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_closed_within_open (p := v) (q := u) (a := a) (b := b) hH4 hH3)
      -- 4.2. mun:subset-transitive X := (v, u), Y := [v, u], Z := (a, b), from 4.1
      have r160_1 : (Set.Ioo v u : Set ℝ) ⊆ (Set.Icc v u : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := v) (b := u))
      have s4_2 : (Set.Ioo v u : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo v u : Set ℝ)) (Y := (Set.Icc v u : Set ℝ)) (Z := (Set.Ioo a b : Set ℝ)) r160_1 s4_1)
      -- 4.3. contradiction
      have s4_3 : ¬ u ∈ (Set.Ioo v u : Set ℝ) := by
        intro hS1
        -- 4.3.1. def:open-interval a := v, b := u, x := u, from S1
        have s4_3_1 : u < u := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := u) (a := v) (b := u))).mp hS1).2
        -- 4.3.2. inequalities
        have s4_3_2 : ¬ u < u := by linarith
        exact s4_3_2 s4_3_1
      -- 4.4. mun:subset-into-difference a := u, X := (a, b), Y := (v, u), from 4.2, 4.3
      have s4_4 : (Set.Ioo v u : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_into_difference (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Ioo v u : Set ℝ)) (a := u) s4_2 s4_3)
      -- 4.5. thm:cauchy-quotient E := (a, b), U := (a, b) ∖ {u}, p := v, q := u, from C1, H10, H11, H12, 1, 2, 4.1, 4.4
      have r177_1 : (Set.Icc v u : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc v u : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc v u : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.Ioo a b : Set ℝ)) s1 (E := (Set.Icc v u : Set ℝ)) s4_1 (f := F) (Set.mapsTo_univ _ _) hH8)
      have r177_2 : (Set.Icc v u : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc v u : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc v u : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.Ioo a b : Set ℝ)) s1 (E := (Set.Icc v u : Set ℝ)) s4_1 (f := G) (Set.mapsTo_univ _ _) hH9)
      have s4_5a : G v ≠ G u := by exact (Parley.Proofs.Wiedijk.Lhopital.CauchyQuotient.cauchy_quotient (E := (Set.Ioo a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ)) s2 (p := v) (q := u) hC1 s4_1 s4_4 (F := F) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) r177_1 r177_2 hH10 hH11 hH12).1
      have s4_5b : ∃ ξ ∈ (Set.Ioo v u : Set ℝ), (F u - F v) / (G u - G v) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by exact (Parley.Proofs.Wiedijk.Lhopital.CauchyQuotient.cauchy_quotient (E := (Set.Ioo a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ)) s2 (p := v) (q := u) hC1 s4_1 s4_4 (F := F) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) r177_1 r177_2 hH10 hH11 hH12).2
      -- 4.6. restate 4.5
      have s4_6 : G v ≠ G u := by exact s4_5a
      -- 4.7. inequalities
      have s4_7 : G u ≠ G v := Ne.symm s4_6
      -- 4.8. obtain ξ from line 4.5
      obtain ⟨ξ, s4_8a, s4_8b⟩ := s4_5b
      -- 4.9. mun:in-subset, from 4.4, 4.8
      have s4_9 : ξ ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo v u : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ)) (u := ξ) s4_4 s4_8a)
      -- 4.10. algebra, from 4.8
      have r199_5 : G u - G v ≠ 0 := by intro hyp; exact s4_6 (by linear_combination (-1) * hyp)
      have r199_6 : G v - G u ≠ 0 := by intro hyp; exact s4_6 (by linear_combination hyp)
      have r199_9 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := by exact (hH12 ξ s4_9)
      have s4_10 : (F v - F u) / (G v - G u) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by have hz1 : G v - G u ≠ 0 := r199_6; have hz2 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := r199_9; have hz3 : G u - G v ≠ 0 := r199_5; linear_combination (norm := (field)) s4_8b
      -- 4.11. def:open-interval a := v, b := u, x := ξ, from 4.8
      have s4_11a : v < ξ := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := v) (b := u))).mp s4_8a).1.2
      have s4_11b : ξ < u := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := v) (b := u))).mp s4_8a).2
      -- 4.12. inequalities
      have s4_12 : -(ξ - u) < -(v - u) := by linarith only [s4_11a]
      -- 4.13. calculation
      have r221_1 : ξ - u < 0 := by linarith only [s4_11b]
      have r221_2 : v - u < 0 := by linarith only [hC1]
      have s4_13 : abs (ξ - u) < abs (v - u) := by
        calc abs (ξ - u) = -(ξ - u) := by exact (Parley.Items.Stdlib.Numbers.def_abs_2 (x := ξ - u)) r221_1
          _ < -(v - u) := s4_12
          _ = abs (v - u) := by exact ((Parley.Items.Stdlib.Numbers.def_abs_2 (x := v - u)) r221_2).symm
      -- 4.14. exhibit, from H12, 4.7, 4.9, 4.10, 4.13
      have s4_14 : ∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ), abs (ξ - u) < abs (v - u) ∧ (F v - F u) / (G v - G u) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := ⟨ξ, s4_9, ⟨s4_13, s4_10⟩⟩
      -- 4.15. join 4.7, 4.14
      have s4_15a : G u ≠ G v := s4_7
      have s4_15b : ∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ), abs (ξ - u) < abs (v - u) ∧ (F v - F u) / (G v - G u) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := s4_14
      exact ⟨s4_15a, s4_15b⟩
    · skip
      -- 4.16. mun:closed-within-open p := u, q := v, from H3, H4
      have s4_16 : (Set.Icc u v : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_closed_within_open (p := u) (q := v) (a := a) (b := b) hH3 hH4)
      -- 4.17. mun:subset-transitive X := (u, v), Y := [u, v], Z := (a, b), from 4.16
      have r242_1 : (Set.Ioo u v : Set ℝ) ⊆ (Set.Icc u v : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := u) (b := v))
      have s4_17 : (Set.Ioo u v : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo u v : Set ℝ)) (Y := (Set.Icc u v : Set ℝ)) (Z := (Set.Ioo a b : Set ℝ)) r242_1 s4_16)
      -- 4.18. contradiction
      have s4_18 : ¬ u ∈ (Set.Ioo u v : Set ℝ) := by
        intro hS2
        -- 4.18.1. def:open-interval a := u, b := v, x := u, from S2
        have s4_18_1 : u < u := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := u) (a := u) (b := v))).mp hS2).1.2
        -- 4.18.2. inequalities
        have s4_18_2 : ¬ u < u := by linarith
        exact s4_18_2 s4_18_1
      -- 4.19. mun:subset-into-difference a := u, X := (a, b), Y := (u, v), from 4.17, 4.18
      have s4_19 : (Set.Ioo u v : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_into_difference (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Ioo u v : Set ℝ)) (a := u) s4_17 s4_18)
      -- 4.20. thm:cauchy-quotient E := (a, b), U := (a, b) ∖ {u}, p := u, q := v, from C2, H10, H11, H12, 1, 2, 4.16, 4.19
      have r259_1 : (Set.Icc u v : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc u v : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc u v : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.Ioo a b : Set ℝ)) s1 (E := (Set.Icc u v : Set ℝ)) s4_16 (f := F) (Set.mapsTo_univ _ _) hH8)
      have r259_2 : (Set.Icc u v : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc u v : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc u v : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.Ioo a b : Set ℝ)) s1 (E := (Set.Icc u v : Set ℝ)) s4_16 (f := G) (Set.mapsTo_univ _ _) hH9)
      have s4_20a : G u ≠ G v := by exact (Parley.Proofs.Wiedijk.Lhopital.CauchyQuotient.cauchy_quotient (E := (Set.Ioo a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ)) s2 (p := u) (q := v) hC2 s4_16 s4_19 (F := F) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) r259_1 r259_2 hH10 hH11 hH12).1
      have s4_20b : ∃ ξ ∈ (Set.Ioo u v : Set ℝ), (F v - F u) / (G v - G u) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by exact (Parley.Proofs.Wiedijk.Lhopital.CauchyQuotient.cauchy_quotient (E := (Set.Ioo a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ)) s2 (p := u) (q := v) hC2 s4_16 s4_19 (F := F) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) r259_1 r259_2 hH10 hH11 hH12).2
      -- 4.21. restate 4.20
      have s4_21 : G u ≠ G v := by exact s4_20a
      -- 4.22. obtain ξ from line 4.20
      obtain ⟨ξ, s4_22a, s4_22b⟩ := s4_20b
      -- 4.23. mun:in-subset, from 4.19, 4.22
      have s4_23 : ξ ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo u v : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ)) (u := ξ) s4_19 s4_22a)
      -- 4.24. def:open-interval a := u, b := v, x := ξ, from 4.22
      have s4_24a : u < ξ := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := u) (b := v))).mp s4_22a).1.2
      have s4_24b : ξ < v := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := u) (b := v))).mp s4_22a).2
      -- 4.25. inequalities
      have s4_25 : ξ - u > 0 := by linarith only [s4_24a]
      -- 4.26. inequalities
      have s4_26 : v - u > 0 := by linarith only [hC2]
      -- 4.27. inequalities
      have s4_27 : ξ - u < v - u := by linarith only [s4_24b]
      -- 4.28. calculation
      have r294_1 : ξ - u ≥ 0 := by linarith only [s4_25]
      have r294_2 : v - u ≥ 0 := by linarith only [s4_26]
      have s4_28 : abs (ξ - u) < abs (v - u) := by
        calc abs (ξ - u) = ξ - u := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := ξ - u)) r294_1
          _ < v - u := s4_27
          _ = abs (v - u) := by exact ((Parley.Items.Stdlib.Numbers.def_abs_1 (x := v - u)) r294_2).symm
      -- 4.29. exhibit, from H12, 4.21, 4.22, 4.23, 4.28
      have s4_29 : ∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ), abs (ξ - u) < abs (v - u) ∧ (F v - F u) / (G v - G u) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := ⟨ξ, s4_23, ⟨s4_28, s4_22b⟩⟩
      -- 4.30. join 4.21, 4.29
      have s4_30a : G u ≠ G v := s4_21
      have s4_30b : ∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({u} : Set ℝ), abs (ξ - u) < abs (v - u) ∧ (F v - F u) / (G v - G u) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := s4_29
      exact ⟨s4_30a, s4_30b⟩
  obtain ⟨s4a, s4b⟩ := s4a_all
  exact ⟨s4a, s4b⟩

end Parley.Proofs.Wiedijk.Lhopital.QuotientTwoPoints
