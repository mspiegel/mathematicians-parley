module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Proofs.Wiedijk.FundamentalCalculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.RateNearAValue

lemma rate_near_a_value (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (G : ℝ → ℝ) (hH4 : Set.MapsTo G (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : ∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ G t - G s ∧ G t - G s ≤ (t - s) * M) (s : ℝ) (hH6 : s ∈ (Set.Icc a b : Set ℝ)) (t : ℝ) (hH7 : t ∈ (Set.Icc a b : Set ℝ)) (hH8 : s < t) (v : ℝ) (η : ℝ) (hH11 : ∀ w ∈ (Set.Icc s t : Set ℝ), abs (f w - v) < η) :
    abs ((G t - G s) / (t - s) - v) ≤ η := by
  -- 1. inequalities
  have s1 : s ≤ t := by linarith only [hH8]
  -- 2. inequalities
  have s2 : t - s > 0 := by linarith only [hH8]
  -- 3. inequalities
  have s3 : t - s ≠ 0 := ne_of_gt (by linarith only [s2])
  -- 4. membership, from H4, H6
  -- 5. membership, from H4, H7
  -- 6. proof
  have s6 : ∀ w ∈ (Set.Icc s t : Set ℝ), v - η ≤ f w ∧ f w ≤ v + η := by
    intro w hK1
    -- 6.1. lem:interval-within, from H6, H7
    have s6_1 : (Set.Icc s t : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.IntervalWithin.interval_within (a := a) (b := b) (u := s) hH6 (v := t) hH7)
    -- 6.2. mun:in-subset, from K1, 6.1
    have s6_2 : w ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc s t : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := w) s6_1 hK1)
    -- 6.3. membership, from H3, 6.2
    -- 6.4. instantiate w := w in H11, from K1
    have s6_4 : abs (f w - v) < η := by exact (hH11 w hK1)
    -- 6.5. mun:abs-difference-lt, from 6.3, 6.4
    have s6_5 : v - η < f w ∧ f w < v + η := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f w) (c := v) (δ := η))).mp s6_4).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f w) (c := v) (δ := η))).mp s6_4).2⟩
    -- 6.6. inequalities
    have s6_6 : v - η ≤ f w := by linarith only [s6_5.1]
    -- 6.7. inequalities
    have s6_7 : f w ≤ v + η := by linarith only [s6_5.2]
    -- 6.8. join 6.6, 6.7
    exact ⟨s6_6, s6_7⟩
  -- 7. D3 g := G, from H5
  have s7 : ∀ p ∈ (Set.Icc a b : Set ℝ), ∀ q ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, p ≤ q ∧ (∀ w ∈ (Set.Icc p q : Set ℝ), m ≤ f w ∧ f w ≤ M) → (q - p) * m ≤ G q - G p ∧ G q - G p ≤ (q - p) * M := hH5
  -- 8. instantiate p := s, q := t, m := v − η, M := v + η in line 7, from H6, H7, 1, 6
  have s8 : (t - s) * (v - η) ≤ G t - G s ∧ G t - G s ≤ (t - s) * (v + η) := by exact (s7 s hH6 t hH7 (v - η) (v + η) ⟨s1, s6⟩)
  -- 9. mun:divide-le x := (t − s)·(v − η), y := G(t) − G(s), c := t − s, from 2, 8
  have s9 : (t - s) * (v - η) / (t - s) ≤ (G t - G s) / (t - s) := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := (t - s) * (v - η)) (y := G t - G s) (c := t - s) s8.1 s2)
  -- 10. mun:divide-le x := G(t) − G(s), y := (t − s)·(v + η), c := t − s, from 2, 8
  have s10 : (G t - G s) / (t - s) ≤ (t - s) * (v + η) / (t - s) := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := G t - G s) (y := (t - s) * (v + η)) (c := t - s) s8.2 s2)
  -- 11. algebra, from 3
  have s11 : (t - s) * (v - η) / (t - s) = v - η := by have hz1 : t - s ≠ 0 := s3; field
  -- 12. algebra, from 3
  have s12 : (t - s) * (v + η) / (t - s) = v + η := by have hz1 : t - s ≠ 0 := s3; field
  -- 13. substitute ((t − s)·(v − η))/(t − s) = v − η (line 11) into line 9
  have r1683_1 : t - s ≠ 0 := by exact s3
  have s13 : v - η ≤ (G t - G s) / (t - s) := Eq.subst (motive := (fun u : ℝ => u ≤ (G t - G s) / (t - s))) s11 s9
  -- 14. substitute ((t − s)·(v + η))/(t − s) = v + η (line 12) into line 10
  have r1687_1 : t - s ≠ 0 := by exact s3
  have s14 : (G t - G s) / (t - s) ≤ v + η := Eq.subst (motive := (fun u : ℝ => (G t - G s) / (t - s) ≤ u)) s12 s10
  -- 15. membership, from 3, 4, 5
  -- 16. mun:abs-difference-le, from 13, 14, 15
  have r1694_1 : t - s ≠ 0 := by exact s3
  exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_le (x := (G t - G s) / (t - s)) (c := v) (δ := η))).mpr ⟨s13, s14⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.RateNearAValue
