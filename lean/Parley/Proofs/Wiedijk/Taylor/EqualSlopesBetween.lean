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
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Taylor.EqualSlopesInside
public import Parley.Stdlib.Derivatives.OpenWithinClosed

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.EqualSlopesBetween

theorem equal_slopes_between (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (a : ℝ) (b : ℝ) (hH6 : (Set.Ioo a b : Set ℝ) ⊆ D) (c : ℝ) (hH7 : c ∈ (Set.Ioo a b : Set ℝ)) (z : ℝ) (hH8 : z ∈ (Set.Ioo a b : Set ℝ)) (hH9 : z ≠ c) (hH10 : ∀ t ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))) (hH11 : ∀ t : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))) (hH12 : f c = g c) (hH13 : f z = g z) :
    (∃ ξ ∈ (Set.Ioo a b : Set ℝ), (c < ξ ∧ ξ < z ∨ z < ξ ∧ ξ < c) ∧ (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ) := by
  -- 1. mun:unequal-cases x := z, y := c, from H9
  have s1 : z < c ∨ c < z := by exact ((Parley.Items.Stdlib.Numbers.mun_unequal_cases (x := z) (y := c))).mp hH9
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. mun:closed-within-open p := z, q := c, from H7, H8
    have s2_1 : (Set.Icc z c : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_closed_within_open (p := z) (q := c) (a := a) (b := b) hH8 hH7)
    -- 2.2. mun:subset-transitive X := [z, c], Y := (a, b), Z := D, from H6, 2.1
    have s2_2 : (Set.Icc z c : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Icc z c : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (Z := D) s2_1 hH6)
    -- 2.3. proof
    have s2_3 : ∀ t ∈ (Set.Icc z c : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε)) := by
      intro t hK1
      -- 2.3.1. mun:in-subset, from K1, 2.1
      have s2_3_1 : t ∈ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc z c : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (u := t) s2_1 hK1)
      -- 2.3.2. instantiate t := t in H10, from 2.3.1
      exact (hH10 t s2_3_1)
    -- 2.4. obtain ξ: thm:equal-slopes-inside u := z, v := c, from C1, H1, H2, H3, H11, H12, H13, 2.2, 2.3
    obtain ⟨ξ, s2_4a, s2_4b⟩ := (Parley.Proofs.Wiedijk.Taylor.EqualSlopesInside.equal_slopes_inside (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (g := g) (u := z) (v := c) hC1 s2_2 s2_3 hH11 hH13 hH12)
    -- 2.5. def:open-interval x := ξ, a := z, b := c, from 2.4
    have s2_5 : z < ξ ∧ ξ < c := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := z) (b := c))).mp s2_4a).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := z) (b := c))).mp s2_4a).2⟩
    -- 2.6. def:between-numbers, from 2.5
    have s2_6 : c < ξ ∧ ξ < z ∨ z < ξ ∧ ξ < c := Or.inr s2_5
    -- 2.7. mun:open-within-closed a := z, b := c
    have s2_7 : (Set.Ioo z c : Set ℝ) ⊆ (Set.Icc z c : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := z) (b := c))
    -- 2.8. mun:in-subset, from 2.4, 2.7
    have s2_8 : ξ ∈ (Set.Icc z c : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo z c : Set ℝ)) (Y := (Set.Icc z c : Set ℝ)) (u := ξ) s2_7 s2_4a)
    -- 2.9. mun:in-subset, from 2.1, 2.8
    have s2_9 : ξ ∈ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc z c : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (u := ξ) s2_1 s2_8)
    -- 2.10. exhibit, from 2.4, 2.6, 2.9
    exact ⟨ξ, s2_9, ⟨s2_6, s2_4b⟩⟩
  · skip
    -- 2.11. mun:closed-within-open p := c, q := z, from H7, H8
    have s2_11 : (Set.Icc c z : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_closed_within_open (p := c) (q := z) (a := a) (b := b) hH7 hH8)
    -- 2.12. mun:subset-transitive X := [c, z], Y := (a, b), Z := D, from H6, 2.11
    have s2_12 : (Set.Icc c z : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Icc c z : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (Z := D) s2_11 hH6)
    -- 2.13. proof
    have s2_13 : ∀ t ∈ (Set.Icc c z : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε)) := by
      intro t hK2
      -- 2.13.1. mun:in-subset, from K2, 2.11
      have s2_13_1 : t ∈ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc c z : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (u := t) s2_11 hK2)
      -- 2.13.2. instantiate t := t in H10, from 2.13.1
      exact (hH10 t s2_13_1)
    -- 2.14. obtain ξ: thm:equal-slopes-inside u := c, v := z, from C2, H1, H2, H3, H11, H12, H13, 2.12, 2.13
    obtain ⟨ξ, s2_14a, s2_14b⟩ := (Parley.Proofs.Wiedijk.Taylor.EqualSlopesInside.equal_slopes_inside (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (g := g) (u := c) (v := z) hC2 s2_12 s2_13 hH11 hH12 hH13)
    -- 2.15. def:open-interval x := ξ, a := c, b := z, from 2.14
    have s2_15 : c < ξ ∧ ξ < z := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := c) (b := z))).mp s2_14a).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := c) (b := z))).mp s2_14a).2⟩
    -- 2.16. def:between-numbers, from 2.15
    have s2_16 : c < ξ ∧ ξ < z ∨ z < ξ ∧ ξ < c := Or.inl s2_15
    -- 2.17. mun:open-within-closed a := c, b := z
    have s2_17 : (Set.Ioo c z : Set ℝ) ⊆ (Set.Icc c z : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := c) (b := z))
    -- 2.18. mun:in-subset, from 2.14, 2.17
    have s2_18 : ξ ∈ (Set.Icc c z : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo c z : Set ℝ)) (Y := (Set.Icc c z : Set ℝ)) (u := ξ) s2_17 s2_14a)
    -- 2.19. mun:in-subset, from 2.11, 2.18
    have s2_19 : ξ ∈ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc c z : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (u := ξ) s2_11 s2_18)
    -- 2.20. exhibit, from 2.14, 2.16, 2.19
    exact ⟨ξ, s2_19, ⟨s2_16, s2_14b⟩⟩

end Parley.Proofs.Wiedijk.Taylor.EqualSlopesBetween
