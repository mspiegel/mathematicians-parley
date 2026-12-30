module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin
public import Parley.Proofs.Wiedijk.FundamentalCalculus.NearFromTheLeft
public import Parley.Proofs.Wiedijk.FundamentalCalculus.NearFromTheRight
public import Parley.Proofs.Wiedijk.FundamentalCalculus.RateNearAValue
public import Parley.Stdlib.Derivatives.IntervalMember
public import Parley.Stdlib.Derivatives.IntervalShrinks
public import Parley.Stdlib.Derivatives.OpenIntervalOpen
public import Parley.Stdlib.Derivatives.OpenWithinClosed

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.DerivativeOfTheRise

lemma derivative_of_the_rise (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH4 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (G : ℝ → ℝ) (hH5 : Set.MapsTo G (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH6 : ∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ G t - G s ∧ G t - G s ≤ (t - s) * M) (x : ℝ) (hH7 : x ∈ (Set.Ioo a b : Set ℝ)) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((G d - G x) / (d - x) - f x) < ε))) := by
  -- 1. mun:open-within-closed
  have s1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
  -- 2. mun:in-subset, from H7, 1
  have s2 : x ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) s1 hH7)
  -- 3. membership, from H3, 2
  -- 4. membership, from H5, 2
  -- 5. def:continuous-on, from H4
  have s5 : ∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ w ∈ (Set.Icc a b : Set ℝ), abs (w - c) < δ → abs (f w - f c) < ε)) := hH4.2
  -- 6. proof
  have s6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < δ → abs ((G d - G x) / (d - x) - f x) < ε)) := by
    intro ε
    intro hK2
    -- 6.1. inequalities
    have s6_1 : ε / 2 > 0 := by linarith only [hK2]
    -- 6.2. instantiate c := x, ε := ε/2 in line 5, from 2, 6.1
    have s6_2 : ∃ δ : ℝ, δ > 0 ∧ (∀ w ∈ (Set.Icc a b : Set ℝ), abs (w - x) < δ → abs (f w - f x) < ε / 2) := by exact (s5 x s2 (ε / 2) s6_1)
    -- 6.3. obtain p from line 6.2
    obtain ⟨p, ⟨s6_3a, s6_3b⟩⟩ := s6_2
    -- 6.4. mun:open-interval-open
    have s6_4 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := by exact (Parley.Stdlib.Derivatives.OpenIntervalOpen.open_interval_open (a := a) (b := b))
    -- 6.5. def:open, from 6.4
    have s6_5 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ y ∈ (Set.Ioo a b : Set ℝ), ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (y - δ) (y + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) := ⟨s6_4.1, s6_4.2⟩
    -- 6.6. instantiate y := x in line 6.5, from H7
    have s6_6 : ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (s6_5.2 x hH7)
    -- 6.7. obtain q from line 6.6
    obtain ⟨q, ⟨s6_7a, s6_7b⟩⟩ := s6_6
    set! m : ℝ := min q p with hD4
    -- 6.8. mun:lt-min z := 0, x := q, y := p, from D4, 6.3, 6.7
    have s6_8 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := q) (y := p))).mpr ⟨s6_7a, s6_3a⟩
    -- 6.9. mun:interval-shrinks a := x, p := q, q := p, from D4, 6.5, 6.7
    have s6_9 : (Set.Ioo (x - m) (x + m) : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalShrinks.interval_shrinks (D := (Set.Ioo a b : Set ℝ)) s6_5.1 (a := x) (p := q) (q := p) s6_7b)
    -- 6.10. mun:subset-transitive, from 1, 6.9
    have s6_10 : (Set.Ioo (x - m) (x + m) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (x - m) (x + m) : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (Z := (Set.Icc a b : Set ℝ)) s6_9 s1)
    -- 6.11. substitute
    have s6_11 : (Set.Ioo (x - m) (x + m) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by
      have c1 : (Set.Icc a b : Set ℝ) = (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.Icc a b : Set ℝ)) (f := G) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (x - m) (x + m) : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact s6_10
      exact row1
    -- 6.12. proof
    have s6_12 : ∀ d : ℝ, 0 < abs (d - x) ∧ abs (d - x) < m → abs ((G d - G x) / (d - x) - f x) < ε := by
      intro d
      intro hK4
      -- 6.12.1. mun:interval-member x := d, a := x, δ := m, from K4
      have s6_12_1 : d ∈ (Set.Ioo (x - m) (x + m) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := d) (a := x) (δ := m) hK4.2)
      -- 6.12.2. mun:in-subset, from 6.10, 6.12.1
      have s6_12_2 : d ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (x - m) (x + m) : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := d) s6_10 s6_12_1)
      -- 6.12.3. mun:abs-positive x := d − x, from K4
      have s6_12_3 : d - x ≠ 0 := by
        have hI : d - x ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (d : ℂ) - (x : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hK4.1))
        exact hI
      -- 6.12.4. membership, from H5, 6.12.2
      -- 6.12.5. mun:min-le x := q, y := p, from D4
      have s6_12_5 : m ≤ p := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_2 (x := q) (y := p))
      -- 6.12.6. transitivity, from K4, 6.12.5
      have s6_12_6 : abs (d - x) < p := by exact lt_of_lt_of_le hK4.2 s6_12_5
      -- 6.12.7. inequalities
      have s6_12_7 : d ≠ x := fun hyp => s6_12_3 (by linarith only [hyp])
      -- 6.12.8. mun:unequal-cases x := d, y := x, from 6.12.7
      have s6_12_8 : d < x ∨ x < d := by exact ((Parley.Items.Stdlib.Numbers.mun_unequal_cases (x := d) (y := x))).mp s6_12_7
      -- 6.12.9. cases, from 6.12.8
      have s6_12_9 : abs ((G d - G x) / (d - x) - f x) ≤ ε / 2 := by
        rcases s6_12_8 with hC1 | hC2
        · skip
          -- 6.12.9.1. proof
          have s6_12_9_1 : ∀ w ∈ (Set.Icc d x : Set ℝ), abs (f w - f x) < ε / 2 := by
            intro w hK5
            -- 6.12.9.1.1. lem:interval-within, from 2, 6.12.2
            have s6_12_9_1_1 : (Set.Icc d x : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin.interval_within (a := a) (b := b) (u := d) s6_12_2 (v := x) s2)
            -- 6.12.9.1.2. mun:in-subset, from K5, 6.12.9.1.1
            have s6_12_9_1_2 : w ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc d x : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := w) s6_12_9_1_1 hK5)
            -- 6.12.9.1.3. lem:near-from-the-left, from K5, 6.12.6
            have s6_12_9_1_3 : abs (w - x) < p := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.NearFromTheLeft.near_from_the_left (d := d) (x := x) (p := p) s6_12_6 (w := w) hK5)
            -- 6.12.9.1.4. instantiate w := w in line 6.3, from 6.12.9.1.2, 6.12.9.1.3
            exact (s6_3b w s6_12_9_1_2 s6_12_9_1_3)
          -- 6.12.9.2. inequalities
          have s6_12_9_2 : x - d ≠ 0 := ne_of_gt (by linarith only [hC1])
          -- 6.12.9.3. lem:rate-near-a-value, from C1, H6, 2, 3, 6.12.2, 6.12.9.1
          have r1900_1 : x - d ≠ 0 := by exact s6_12_9_2
          have s6_12_9_3 : abs ((G x - G d) / (x - d) - f x) ≤ ε / 2 := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.RateNearAValue.rate_near_a_value (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) hH6 (s := d) s6_12_2 (t := x) s2 hC1 (v := f x) (η := ε / 2) s6_12_9_1)
          -- 6.12.9.4. algebra, from 6.12.3, 6.12.9.2
          have s6_12_9_4 : (G x - G d) / (x - d) = (G d - G x) / (d - x) := by have hz1 : x - d ≠ 0 := s6_12_9_2; have hz2 : d - x ≠ 0 := s6_12_3; field
          -- 6.12.9.5. substitute (G(x) − G(d))/(x − d) = (G(d) − G(x))/(d − x) (line 6.12.9.4) into line 6.12.9.3
          have r1909_1 : d - x ≠ 0 := by exact s6_12_3
          exact Eq.subst (motive := (fun t : ℝ => abs (t - f x) ≤ ε / 2)) s6_12_9_4 s6_12_9_3
        · skip
          -- 6.12.9.6. proof
          have s6_12_9_6 : ∀ w ∈ (Set.Icc x d : Set ℝ), abs (f w - f x) < ε / 2 := by
            intro w hK6
            -- 6.12.9.6.1. lem:interval-within, from 2, 6.12.2
            have s6_12_9_6_1 : (Set.Icc x d : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin.interval_within (a := a) (b := b) (u := x) s2 (v := d) s6_12_2)
            -- 6.12.9.6.2. mun:in-subset, from K6, 6.12.9.6.1
            have s6_12_9_6_2 : w ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc x d : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := w) s6_12_9_6_1 hK6)
            -- 6.12.9.6.3. lem:near-from-the-right, from K6, 6.12.6
            have s6_12_9_6_3 : abs (w - x) < p := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.NearFromTheRight.near_from_the_right (d := d) (x := x) (p := p) s6_12_6 (w := w) hK6)
            -- 6.12.9.6.4. instantiate w := w in line 6.3, from 6.12.9.6.2, 6.12.9.6.3
            exact (s6_3b w s6_12_9_6_2 s6_12_9_6_3)
          -- 6.12.9.7. lem:rate-near-a-value, from C2, H6, 2, 3, 6.12.2, 6.12.9.6
          have r1932_1 : d - x ≠ 0 := by exact s6_12_3
          exact (Parley.Proofs.Wiedijk.FundamentalCalculus.RateNearAValue.rate_near_a_value (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) hH6 (s := x) s2 (t := d) s6_12_2 hC2 (v := f x) (η := ε / 2) s6_12_9_6)
      -- 6.12.10. inequalities
      have s6_12_10 : ε / 2 < ε := by linarith only [hK2]
      -- 6.12.11. mun:abs-real
      have r1943_2 : d - x ≠ 0 := by exact s6_12_3
      -- 6.12.12. transitivity, from 6.12.9, 6.12.10
      have r1948_1 : d - x ≠ 0 := by exact s6_12_3
      exact lt_of_le_of_lt s6_12_9 s6_12_10
    -- 6.13. exhibit, from 6.8, 6.11, 6.12
    exact ⟨m, ⟨⟨s6_8, s6_11⟩, s6_12⟩⟩
  -- 7. def:has-derivative f := G, L := f(x), c := x, from 6
  exact s6

end Parley.Proofs.Wiedijk.FundamentalCalculus.DerivativeOfTheRise
