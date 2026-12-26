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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin
public import Parley.Stdlib.Continuity.ContinuousOnPart
public import Parley.Stdlib.Derivatives.DerivativeUnique
public import Parley.Stdlib.Derivatives.MeanValueOnPart
public import Parley.Stdlib.Derivatives.OpenWithinClosed

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.PieceCloseToChange

lemma piece_close_to_change (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (F : ℝ → ℝ) (hH4 : Set.MapsTo F (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε)))) (hH6 : ∀ x ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((F d - F x) / (d - x) - f x) < ε))) (η : ℝ) (δ : ℝ) (hH9 : ∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), abs (x - y) < δ → abs (f x - f y) < η) (u : ℝ) (hH10 : u ∈ (Set.Icc a b : Set ℝ)) (v : ℝ) (hH11 : v ∈ (Set.Icc a b : Set ℝ)) (s : ℝ) (hH12 : s ∈ (Set.Icc a b : Set ℝ)) (hH13 : u ≤ s) (hH14 : s ≤ v) (hH15 : v - u < δ) :
    abs (f s * (v - u) - (F v - F u)) ≤ η * (v - u) := by
  -- 1. def:interval x := u, from H10
  have s1 : (True ∧ a ≤ u) ∧ u ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := a) (b := b))).mp hH10).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := a) (b := b))).mp hH10).2⟩
  -- 2. def:interval x := v, from H11
  have s2 : (True ∧ a ≤ v) ∧ v ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := v) (a := a) (b := b))).mp hH11).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := v) (a := a) (b := b))).mp hH11).2⟩
  -- 3. membership, from H4, H10
  -- 4. membership, from H4, H11
  -- 5. membership, from H3, H12
  -- 6. transitivity, from H13, H14
  have s6 : u ≤ v := by exact le_trans hH13 hH14
  -- 7. mun:le-cases x := u, y := v, from 6
  have s7 : u < v ∨ u = v := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := u) (y := v))).mp s6
  -- 8. cases, from 7
  rcases s7 with hC1 | hC2
  · skip
    -- 8.1. lem:interval-within, from H10, H11
    have s8_1 : (Set.Icc u v : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin.interval_within (a := a) (b := b) (u := u) hH10 (v := v) hH11)
    -- 8.2. mun:interval-real
    have s8_2 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
    -- 8.3. thm:continuous-on-part D := [a, b], E := [u, v], f := F, from H5, 8.1, 8.2
    have s8_3 : (Set.Icc u v : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc u v : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc u v : Set ℝ), abs (x - c) < δ → abs (F x - F c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousOnPart.continuous_on_part (D := (Set.Icc a b : Set ℝ)) s8_2 (E := (Set.Icc u v : Set ℝ)) s8_1 (f := F) (Set.mapsTo_univ _ _) hH5)
    -- 8.4. proof
    have s8_4 : ∀ x ∈ (Set.Ioo u v : Set ℝ), x ∈ (Set.Ioo a b : Set ℝ) := by
      intro x hK1
      -- 8.4.1. def:open-interval a := u, b := v, from K1
      have s8_4_1 : u < x ∧ x < v := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := u) (b := v))).mp hK1).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := u) (b := v))).mp hK1).2⟩
      -- 8.4.2. transitivity, from 1, 8.4.1
      have s8_4_2 : a < x := by exact lt_of_le_of_lt s1.1.2 s8_4_1.1
      -- 8.4.3. transitivity, from 2, 8.4.1
      have s8_4_3 : x < b := by exact lt_of_lt_of_le s8_4_1.2 s2.2
      -- 8.4.4. def:open-interval, from 8.4.2, 8.4.3
      exact ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := a) (b := b))).mpr ⟨⟨by trivial, s8_4_2⟩, s8_4_3⟩
    -- 8.5. proof
    have s8_5 : ∀ x ∈ (Set.Ioo u v : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((F d - F x) / (d - x) - L) < ε)) := by
      intro x hK2
      -- 8.5.1. instantiate x := x in line 8.4, from K2
      have s8_5_1 : x ∈ (Set.Ioo a b : Set ℝ) := by exact (s8_4 x hK2)
      -- 8.5.2. instantiate x := x in H6, from 8.5.1
      have s8_5_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((F d - F x) / (d - x) - f x) < ε)) := by exact (hH6 x s8_5_1)
      -- 8.5.3. mun:in-subset, from 8.5.1
      have r355_1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
      have s8_5_3 : x ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) r355_1 s8_5_1)
      -- 8.5.4. def:differentiable-at f := F, from 8.5.2
      exact ⟨f x, s8_5_2⟩
    -- 8.6. def:differentiable-on, from 8.5
    have s8_6 : ∀ c ∈ (Set.Ioo u v : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((F x - F c) / (x - c) - L) < ε)) := s8_5
    -- 8.7. inequalities
    have s8_7 : v - u > 0 := by linarith only [hC1]
    -- 8.8. inequalities
    have s8_8 : v - u ≠ 0 := ne_of_gt (by linarith only [s8_7])
    -- 8.9. obtain ξ: thm:mean-value-on-part D := [a, b], a := u, b := v, f := F, from C1, 8.1, 8.2, 8.3, 8.6
    have r377_1 : v - u ≠ 0 := by exact s8_8
    obtain ⟨ξ, s8_9a, s8_9b⟩ := (Parley.Stdlib.Derivatives.MeanValueOnPart.mean_value_on_part (D := (Set.Icc a b : Set ℝ)) s8_2 (a := u) (b := v) hC1 s8_1 (f := F) (Set.mapsTo_univ _ _) s8_3 s8_6)
    -- 8.10. instantiate x := ξ in line 8.4, from 8.9
    have s8_10 : ξ ∈ (Set.Ioo a b : Set ℝ) := by exact (s8_4 ξ s8_9a)
    -- 8.11. instantiate x := ξ in H6, from 8.10
    have s8_11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((F x - F ξ) / (x - ξ) - f ξ) < ε)) := by exact (hH6 ξ s8_10)
    -- 8.12. mun:in-subset, from 8.10
    have r387_1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
    have s8_12 : ξ ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := ξ) r387_1 s8_10)
    -- 8.13. membership, from H3, 8.12
    -- 8.14. membership, from 3, 4, 8.8
    -- 8.15. thm:derivative-unique D := [a, b], f := F, c := ξ, L := (F(v) − F(u))/(v − u), M := f(ξ), from 8.2, 8.9, 8.11, 8.13, 8.14
    have r397_1 : v - u ≠ 0 := by exact s8_8
    have s8_15 : (F v - F u) / (v - u) = f ξ := by exact (Parley.Stdlib.Derivatives.DerivativeUnique.derivative_unique (D := (Set.Icc a b : Set ℝ)) s8_2 (f := F) (Set.mapsTo_univ _ _) (c := ξ) (L := (F v - F u) / (v - u)) (M := f ξ) s8_9b s8_11)
    -- 8.16. algebra, from 8.8, 8.15
    have s8_16 : F v - F u = f ξ * (v - u) := by have hz1 : v - u ≠ 0 := s8_8; linear_combination (norm := (field)) (-u + v) * s8_15
    -- 8.17. def:open-interval a := u, b := v, x := ξ, from 8.9
    have s8_17 : u < ξ ∧ ξ < v := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := u) (b := v))).mp s8_9a).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := u) (b := v))).mp s8_9a).2⟩
    -- 8.18. inequalities
    have s8_18 : v < u + δ := by linarith only [hH15]
    -- 8.19. inequalities
    have s8_19 : u + δ < ξ + δ := by linarith only [s8_17.1]
    -- 8.20. calculation
    have s8_20 : s < ξ + δ := by
      calc s ≤ v := hH14
        _ < u + δ := s8_18
        _ < ξ + δ := s8_19
    -- 8.21. transitivity, from 8.17, 8.18
    have s8_21 : ξ < u + δ := by exact lt_trans s8_17.2 s8_18
    -- 8.22. inequalities
    have s8_22 : ξ - δ < u := by linarith only [s8_21]
    -- 8.23. transitivity, from H13, 8.22
    have s8_23 : ξ - δ < s := by exact lt_of_lt_of_le s8_22 hH13
    -- 8.24. mun:abs-difference-lt x := s, c := ξ, from 8.20, 8.23
    have s8_24 : abs (s - ξ) < δ := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := s) (c := ξ) (δ := δ))).mpr ⟨s8_23, s8_20⟩
    -- 8.25. instantiate x := s, y := ξ in H9, from H12, 8.12, 8.24
    have s8_25 : abs (f s - f ξ) < η := by exact (hH9 s hH12 ξ s8_12 s8_24)
    -- 8.26. mun:abs-real x := f(s) − f(ξ)
    -- 8.27. inequalities
    have s8_27 : abs (f s - f ξ) ≤ η := by linarith only [s8_25]
    -- 8.28. mun:multiply-le x := |f(s) − f(ξ)|, y := η, c := v − u, from 8.7, 8.27
    have s8_28 : (v - u) * abs (f s - f ξ) ≤ (v - u) * η := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := abs (f s - f ξ)) (y := η) (c := v - u) s8_27 s8_7)
    -- 8.29. def:abs x := v − u
    have r456_1 : v - u ≥ 0 := by linarith only [s8_7]
    have s8_29 : abs (v - u) = v - u := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := v - u)) r456_1
    -- 8.30. algebra
    have s8_30 : f s * (v - u) - f ξ * (v - u) = (v - u) * (f s - f ξ) := by ring1
    -- 8.31. calculation
    calc abs (f s * (v - u) - (F v - F u)) = abs (f s * (v - u) - f ξ * (v - u)) := congrArg (fun t : ℝ => abs (f s * (v - u) - t)) s8_16
      _ = abs ((v - u) * (f s - f ξ)) := congrArg (fun t : ℝ => abs t) s8_30
      _ = abs (v - u) * abs (f s - f ξ) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := v - u) (y := f s - f ξ))
      _ = (v - u) * abs (f s - f ξ) := congrArg (fun t : ℝ => t * abs (f s - f ξ)) s8_29
      _ ≤ (v - u) * η := s8_28
      _ = η * (v - u) := by ring1
  · skip
    -- 8.32. calculation
    have s8_32 : f s * (v - u) - (F v - F u) = 0 := by
      calc f s * (v - u) - (F v - F u) = f s * (v - v) - (F v - F v) := congrArg (fun t : ℝ => f s * (v - t) - (F v - F t)) hC2
        _ = 0 := by ring1
    -- 8.33. algebra, from C2
    have s8_33 : 0 = η * (v - u) := by linear_combination (η) * hC2
    -- 8.34. inequalities
    have s8_34 : 0 ≤ η * (v - u) := by linarith only [s8_33]
    -- 8.35. calculation
    calc abs (f s * (v - u) - (F v - F u)) = abs 0 := congrArg (fun t : ℝ => abs t) s8_32
      _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
      _ ≤ η * (v - u) := s8_34

end Parley.Proofs.Wiedijk.FundamentalCalculus.PieceCloseToChange
