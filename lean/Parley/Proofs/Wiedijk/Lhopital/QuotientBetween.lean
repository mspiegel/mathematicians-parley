module

public import Reasoning
public import Mathlib.Algebra.Group.Basic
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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Lhopital.QuotientTwoPoints
public import Parley.Stdlib.Derivatives.ContinuousExtension
public import Parley.Stdlib.Derivatives.DerivativeLocalOn
public import Parley.Stdlib.Derivatives.OpenIntervalOpen
public import Parley.Stdlib.Derivatives.OpenWithoutPoint

/-! Written from proofs/wiedijk/lhopital.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Lhopital.QuotientBetween

lemma quotient_between (a : ℝ) (b : ℝ) (c : ℝ) (hH3 : c ∈ (Set.Ioo a b : Set ℝ)) (f : ℝ → ℝ) (hH4 : Set.MapsTo f ((Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH5 : Set.MapsTo g ((Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Set.univ : Set ℝ)) (hH6 : ∀ d ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε))) (hH7 : ∀ d ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε))) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - 0) < ε))) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (g x - 0) < ε))) (hH10 : ∀ t ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) t ≠ 0) (x : ℝ) (hH11 : x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) :
    g x ≠ 0 ∧ (∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), abs (ξ - c) < abs (x - c) ∧ f x / g x = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) ξ / (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) ξ) := by
  set! F : ℝ → ℝ := fun t : ℝ => @ite _ (t = c) (Classical.propDecidable (t = c)) 0 (f t) with hD1
  set! G : ℝ → ℝ := fun t : ℝ => @ite _ (t = c) (Classical.propDecidable (t = c)) 0 (g t) with hD2
  -- 1. mun:open-interval-real
  have s1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := a) (b := b))
  -- 2. mun:difference-subset
  have s2 : (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := (Set.Ioo a b : Set ℝ)) (Y := ({c} : Set ℝ)))
  -- 3. mun:subset-transitive X := (a, b) ∖ {c}, Y := (a, b), Z := ℝ, from 1, 2
  have s3 : (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (Z := (Set.univ : Set ℝ)) s2 s1)
  -- 4. mun:subset-self
  have s4 : (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)))
  -- 5. algebra
  have s5 : c = c := by ring1
  -- 6. D1, from H3, 5
  have s6 : F c = 0 := by simp (disch := omega) only [hD1, ↓ite_eq_left s5]
  -- 7. D2, from H3, 5
  have s7 : G c = 0 := by simp (disch := omega) only [hD2, ↓ite_eq_left s5]
  -- 8. proof
  have s8 : ∀ t ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), F t = f t := by
    intro t hK1
    -- 8.1. mun:remove-member, from K1
    have s8_1 : t ∈ (Set.Ioo a b : Set ℝ) ∧ t ≠ c := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo a b : Set ℝ)) (a := c) (u := t))).mp hK1).1, by
      have hI : t ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo a b : Set ℝ)) (a := c) (u := t))).mp hK1).2)
      exact hI⟩
    -- 8.2. D1, from 8.1
    simp (disch := omega) only [hD1, ↓ite_eq_right s8_1.2]
  -- 9. proof
  have s9 : ∀ t ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), G t = g t := by
    intro t hK2
    -- 9.1. mun:remove-member, from K2
    have s9_1 : t ∈ (Set.Ioo a b : Set ℝ) ∧ t ≠ c := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo a b : Set ℝ)) (a := c) (u := t))).mp hK2).1, by
      have hI : t ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo a b : Set ℝ)) (a := c) (u := t))).mp hK2).2)
      exact hI⟩
    -- 9.2. D2, from 9.1
    simp (disch := omega) only [hD2, ↓ite_eq_right s9_1.2]
  -- 10. proof
  have s10 : ∀ t ∈ (Set.Ioo a b : Set ℝ), True := by
    intro t hK3
    -- 10.1. axi:excluded-middle
    have s10_1 : t = c ∨ t ≠ c := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := t = c))
    -- 10.2. cases, from 10.1
    -- what this block shows, Lean's types give
    exact trivial
  -- 11. mun:function-into, from 10
  have s11 : Set.MapsTo F (Set.Ioo a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := F) (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 12. proof
  have s12 : ∀ t ∈ (Set.Ioo a b : Set ℝ), True := by
    intro t hK4
    -- 12.1. axi:excluded-middle
    have s12_1 : t = c ∨ t ≠ c := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := t = c))
    -- 12.2. cases, from 12.1
    -- what this block shows, Lean's types give
    exact trivial
  -- 13. mun:function-into, from 12
  have s13 : Set.MapsTo G (Set.Ioo a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := G) (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 14. thm:continuous-extension U := (a, b), L := 0, from H3, H6, H8, 1, 6, 8, 11
  have r445_1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := by exact (Parley.Stdlib.Derivatives.OpenIntervalOpen.open_interval_open (a := a) (b := b))
  have s14 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) ∧ (∀ c ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε))) := by exact (Parley.Stdlib.Derivatives.ContinuousExtension.continuous_extension (U := (Set.Ioo a b : Set ℝ)) s1 r445_1 (c := c) hH3 (L := (0 : ℝ)) (f := f) (Set.mapsTo_univ _ _) (F := F) (Set.mapsTo_univ _ _) s8 s6 hH6 hH8)
  -- 15. thm:continuous-extension U := (a, b), L := 0, f := g, F := G, from H3, H7, H9, 1, 7, 9, 13
  have r449_1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := by exact (Parley.Stdlib.Derivatives.OpenIntervalOpen.open_interval_open (a := a) (b := b))
  have s15 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) ∧ (∀ c ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε))) := by exact (Parley.Stdlib.Derivatives.ContinuousExtension.continuous_extension (U := (Set.Ioo a b : Set ℝ)) s1 r449_1 (c := c) hH3 (L := (0 : ℝ)) (f := g) (Set.mapsTo_univ _ _) (F := G) (Set.mapsTo_univ _ _) s9 s7 hH7 hH9)
  -- 16. mun:open-without-point U := (a, b), from H3, 1
  have r453_1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := by exact (Parley.Stdlib.Derivatives.OpenIntervalOpen.open_interval_open (a := a) (b := b))
  have s16 : (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) := by exact (Parley.Stdlib.Derivatives.OpenWithoutPoint.open_without_point (U := (Set.Ioo a b : Set ℝ)) s1 r453_1 (c := c) hH3)
  -- 17. thm:derivative-local-on D := (a, b) ∖ {c}, E := (a, b), U := (a, b) ∖ {c}, from H6, 1, 2, 3, 4, 8, 11, 16
  have s17 : ∀ d ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((F x - F d) / (x - d) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLocalOn.derivative_local_on (D := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) s3 (E := (Set.Ioo a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) s4 s2 s16 (f := f) (Set.mapsTo_univ _ _) (F := F) (Set.mapsTo_univ _ _) s8 hH6).1
  -- 18. thm:derivative-local-on D := (a, b) ∖ {c}, E := (a, b), U := (a, b) ∖ {c}, from H6, 1, 2, 3, 4, 8, 11, 16
  have s18 : ∀ t ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) t = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) t := by exact (Parley.Stdlib.Derivatives.DerivativeLocalOn.derivative_local_on (D := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) s3 (E := (Set.Ioo a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) s4 s2 s16 (f := f) (Set.mapsTo_univ _ _) (F := F) (Set.mapsTo_univ _ _) s8 hH6).2
  -- 19. thm:derivative-local-on D := (a, b) ∖ {c}, E := (a, b), U := (a, b) ∖ {c}, f := g, F := G, from H7, 1, 2, 3, 4, 9, 13, 16
  have s19 : ∀ d ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((G x - G d) / (x - d) - L) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLocalOn.derivative_local_on (D := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) s3 (E := (Set.Ioo a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) s4 s2 s16 (f := g) (Set.mapsTo_univ _ _) (F := G) (Set.mapsTo_univ _ _) s9 hH7).1
  -- 20. thm:derivative-local-on D := (a, b) ∖ {c}, E := (a, b), U := (a, b) ∖ {c}, f := g, F := G, from H7, 1, 2, 3, 4, 9, 13, 16
  have s20 : ∀ t ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) t = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) t := by exact (Parley.Stdlib.Derivatives.DerivativeLocalOn.derivative_local_on (D := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) s3 (E := (Set.Ioo a b : Set ℝ)) s1 (U := (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) s4 s2 s16 (f := g) (Set.mapsTo_univ _ _) (F := G) (Set.mapsTo_univ _ _) s9 hH7).2
  -- 21. proof
  have s21 : ∀ t ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) t ≠ 0 := by
    intro t hK5
    -- 21.1. restate 20
    have s21_1 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) t = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) t := by exact (s20 t hK5)
    -- 21.2. substitute G′(t) = g′(t) (line 21.1) into H10
    exact Eq.subst (motive := (fun u : ℝ => u ≠ 0)) s21_1.symm (hH10 t hK5)
  -- 22. mun:remove-member, from H11
  have s22 : x ∈ (Set.Ioo a b : Set ℝ) ∧ x ≠ c := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo a b : Set ℝ)) (a := c) (u := x))).mp hH11).1, by
    have hI : x ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo a b : Set ℝ)) (a := c) (u := x))).mp hH11).2)
    exact hI⟩
  -- 23. lem:quotient-two-points u := c, v := x, from H3, 11, 13, 14, 15, 17, 19, 21, 22
  have s23a : G c ≠ G x := by exact (Parley.Proofs.Wiedijk.Lhopital.QuotientTwoPoints.quotient_two_points (a := a) (b := b) (u := c) hH3 (v := x) s22.1 s22.2 (F := F) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) s14 s15 s17 s19 s21).1
  have s23b : ∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), abs (ξ - c) < abs (x - c) ∧ (F x - F c) / (G x - G c) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by exact (Parley.Proofs.Wiedijk.Lhopital.QuotientTwoPoints.quotient_two_points (a := a) (b := b) (u := c) hH3 (v := x) s22.1 s22.2 (F := F) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) s14 s15 s17 s19 s21).2
  -- 24. restate 23
  have s24 : G c ≠ G x := by exact s23a
  -- 25. substitute G(c) = 0 (line 7) into line 24
  have s25 : 0 ≠ G x := Eq.subst (motive := (fun t : ℝ => t ≠ G x)) s7 s24
  -- 26. inequalities
  have s26 : G x ≠ 0 := Ne.symm s25
  -- 27. obtain ξ from line 23
  obtain ⟨ξ, s27a, s27b⟩ := s23b
  -- 28. restate 27
  have s28 : (F x - F c) / (G x - G c) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by exact s27b.2
  -- 29. substitute
  have r507_1 : 0 ≠ G x := by exact Ne.symm s26
  have r507_4 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := by exact (s21 ξ s27a)
  have s29 : F x / G x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by
    have c1 : F x - F c = F x := by (have hyp := congrArg (fun t : ℝ => F x - t) s6; push_cast [sub_zero] at hyp ⊢; exact_mod_cast hyp)
    have row1 : F x / (G x - G c) = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by (have hyp := Eq.subst (motive := (fun t : ℝ => t / (G x - G c) = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ e : ℝ, 0 < abs (e - d) ∧ abs (e - d) < δ → abs ((F e - F d) / (e - d) - L) < ε)))) ξ / (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ e : ℝ, 0 < abs (e - d) ∧ abs (e - d) < δ → abs ((G e - G d) / (e - d) - L) < ε)))) ξ)) c1 s28; push_cast at hyp ⊢; exact_mod_cast hyp)
    have c2 : G x - G c = G x := by (have hyp := congrArg (fun t : ℝ => G x - t) s7; push_cast [sub_zero] at hyp ⊢; exact_mod_cast hyp)
    have row2 : F x / G x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by (have hyp := Eq.subst (motive := (fun t : ℝ => F x / t = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ e : ℝ, 0 < abs (e - d) ∧ abs (e - d) < δ → abs ((F e - F d) / (e - d) - L) < ε)))) ξ / (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ e : ℝ, 0 < abs (e - d) ∧ abs (e - d) < δ → abs ((G e - G d) / (e - d) - L) < ε)))) ξ)) c2 row1; push_cast at hyp ⊢; exact_mod_cast hyp)
    exact row2
  -- 30. instantiate t := x in line 8, from H11
  have s30 : F x = f x := by exact (s8 x hH11)
  -- 31. instantiate t := x in line 9, from H11
  have s31 : G x = g x := by exact (s9 x hH11)
  -- 32. instantiate t := ξ in line 18, from 27
  have s32 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) ξ := by exact (s18 ξ s27a)
  -- 33. instantiate t := ξ in line 20, from 27
  have s33 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) ξ := by exact (s20 ξ s27a)
  -- 34. substitute F(x) = f(x) (line 30) into line 29
  have r529_1 : 0 ≠ G x := by exact Ne.symm s26
  have r529_2 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := by exact (s21 ξ s27a)
  have s34 : f x / G x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by (have hyp := Eq.subst (motive := (fun t : ℝ => t / G x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - c) ∧ abs (d - c) < δ → abs ((F d - F c) / (d - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - c) ∧ abs (d - c) < δ → abs ((G d - G c) / (d - c) - L) < ε)))) ξ)) s30 s29; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 35. substitute G(x) = g(x) (line 31) into line 34
  have r534_1 : g x ≠ 0 := Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s31 s26
  have r534_2 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := by exact (s21 ξ s27a)
  have s35 : f x / g x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by (have hyp := Eq.subst (motive := (fun t : ℝ => f x / t = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - c) ∧ abs (d - c) < δ → abs ((F d - F c) / (d - c) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - c) ∧ abs (d - c) < δ → abs ((G d - G c) / (d - c) - L) < ε)))) ξ)) s31 s34; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 36. substitute F′(ξ) = f′(ξ) (line 32) into line 35
  have r539_1 : g x ≠ 0 := Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s31 s26
  have r539_2 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ ≠ 0 := by exact (s21 ξ s27a)
  have s36 : f x / g x = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) ξ / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((G x - G c) / (x - c) - L) < ε)))) ξ := by (have hyp := Eq.subst (motive := (fun t : ℝ => f x / g x = t / (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - c) ∧ abs (d - c) < δ → abs ((G d - G c) / (d - c) - L) < ε)))) ξ)) s32 s35; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 37. substitute G′(ξ) = g′(ξ) (line 33) into line 36
  have r544_1 : g x ≠ 0 := Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s31 s26
  have r544_2 : (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) ξ ≠ 0 := by exact (hH10 ξ s27a)
  have s37 : f x / g x = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) ξ / (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) ξ := by (have hyp := Eq.subst (motive := (fun t : ℝ => f x / g x = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ e : ℝ, 0 < abs (e - d) ∧ abs (e - d) < δ → abs ((f e - f d) / (e - d) - L) < ε)))) ξ / t)) s33 s36; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 38. restate 27
  have s38 : abs (ξ - c) < abs (x - c) := by exact s27b.1
  -- 39. exhibit, from H10, 27, 37, 38
  have r552_1 : g x ≠ 0 := Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s31 s26
  have s39 : ∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), abs (ξ - c) < abs (x - c) ∧ f x / g x = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) ξ / (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) ξ := ⟨ξ, s27a, ⟨s27b.1, s37⟩⟩
  -- 40. substitute G(x) = g(x) (line 31) into line 26
  have s40 : g x ≠ 0 := Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s31 s26
  -- 41. join 39, 40
  have s41a : g x ≠ 0 := s40
  have s41b : ∃ ξ ∈ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ), abs (ξ - c) < abs (x - c) ∧ f x / g x = (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((f x - f d) / (x - d) - L) < ε)))) ξ / (fun d : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (d - δ) (d + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - d) ∧ abs (x - d) < δ → abs ((g x - g d) / (x - d) - L) < ε)))) ξ := s39
  exact ⟨s41a, s41b⟩

end Parley.Proofs.Wiedijk.Lhopital.QuotientBetween
