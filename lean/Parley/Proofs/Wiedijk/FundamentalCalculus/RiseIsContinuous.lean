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
public import Mathlib.Order.Basic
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.ChangeAtMost
public import Parley.Stdlib.Continuity.ExtremeValue
public import Parley.Stdlib.Continuity.ExtremeValueMinimum
public import Parley.Stdlib.Numbers.AbsBounds
public import Parley.Stdlib.Numbers.AbsDifferenceSwap

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.RiseIsContinuous

lemma rise_is_continuous (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (G : ℝ → ℝ) (hH6 : Set.MapsTo G (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH7 : ∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ G t - G s ∧ G t - G s ≤ (t - s) * M) :
    ((Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε)))) := by
  -- 1. obtain p: thm:extreme-value-minimum, from H3, H5
  obtain ⟨p, s1a, s1b⟩ := (Parley.Stdlib.Continuity.ExtremeValueMinimum.extreme_value_minimum (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5)
  -- 2. obtain q: thm:extreme-value, from H3, H5
  obtain ⟨q, s2a, s2b⟩ := (Parley.Stdlib.Continuity.ExtremeValue.extreme_value (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5)
  -- 3. membership, from H4, 1
  -- 4. membership, from H4, 2
  set! K : ℝ := abs (f p) + abs (f q) + 1 with hD4
  -- 5. mun:abs-nonneg, from 3
  have s5 : abs (f p) ≥ 0 := by
    have hI : abs (f p) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (f p : ℂ))))
    exact hI
  -- 6. mun:abs-nonneg, from 4
  have s6 : abs (f q) ≥ 0 := by
    have hI : abs (f q) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (f q : ℂ))))
    exact hI
  -- 7. inequalities, from D4, 5, 6
  have s7 : K > 0 := by linarith only [s5, s6, hD4]
  -- 8. mun:abs-bounds, from 3
  have s8 : -f p ≤ abs (f p) := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := f p)).2
  -- 9. mun:abs-bounds, from 4
  have s9 : f q ≤ abs (f q) := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := f q)).1
  -- 10. inequalities, from D4, 6, 8
  have s10 : -f p ≤ K := by linarith only [s6, s8, hD4]
  -- 11. inequalities
  have s11 : -K ≤ f p := by linarith only [s10]
  -- 12. inequalities, from D4, 5, 9
  have s12 : f q ≤ K := by linarith only [s5, s9, hD4]
  -- 13. proof
  have s13 : ∀ w ∈ (Set.Icc a b : Set ℝ), -K ≤ f w ∧ f w ≤ K := by
    intro w hK1
    -- 13.1. membership, from H4, K1
    -- 13.2. instantiate w := w in line 1, from K1
    have s13_2 : f p ≤ f w := by exact (s1b w hK1)
    -- 13.3. instantiate w := w in line 2, from K1
    have s13_3 : f w ≤ f q := by exact (s2b w hK1)
    -- 13.4. transitivity, from 11, 13.2
    have s13_4 : -K ≤ f w := by exact le_trans s11 s13_2
    -- 13.5. transitivity, from 12, 13.3
    have s13_5 : f w ≤ K := by exact le_trans s13_3 s12
    -- 13.6. join 13.4, 13.5
    exact ⟨s13_4, s13_5⟩
  -- 14. proof
  have s14 : ∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (G x - G c) < ε)) := by
    intro c hK2
    intro ε
    intro hK4
    -- 14.1. inequalities
    have s14_1 : K ≠ 0 := ne_of_gt (by linarith only [s7])
    set! r : ℝ := ε / K with hD5
    -- 14.2. mun:quotient-positive x := ε, y := K, from D5, K4, 7
    have s14_2 : r > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := K) hK4 s7)
    -- 14.3. proof
    have s14_3 : ∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < r → abs (G x - G c) < ε := by
      intro x hK5
      intro hK6
      -- 14.3.1. mun:less-scaled x := |x − c|, y := r, c := K, from K6, 7
      have s14_3_1 : K * abs (x - c) < K * r := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := abs (x - c)) (y := r) (c := K) s7)).mp hK6
      -- 14.3.2. algebra, from D5, 14.1
      have s14_3_2 : K * r = ε := by
        simp only [hD5] at ⊢
        have hz1 : K ≠ 0 := s14_1; field
      -- 14.3.3. transitivity, from 14.3.1, 14.3.2
      have s14_3_3 : K * abs (x - c) < ε := by exact LT.lt.trans_eq s14_3_1 s14_3_2
      -- 14.3.4. axi:excluded-middle
      have s14_3_4 : x ≤ c ∨ ¬ x ≤ c := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x ≤ c))
      -- 14.3.5. cases, from 14.3.4
      have s14_3_5 : abs (G x - G c) ≤ K * abs (x - c) := by
        rcases s14_3_4 with hC1 | hC2
        · skip
          -- 14.3.5.1. lem:change-at-most, from C1, H7, K2, K5, 13
          have s14_3_5_1 : abs (G c - G x) ≤ (c - x) * K := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.ChangeAtMost.change_at_most (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) hH7 (K := K) s13 (s := x) hK5 (t := c) hK2 hC1)
          -- 14.3.5.2. mun:abs-bounds x := x − c
          have s14_3_5_2 : -(x - c) ≤ abs (x - c) := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := x - c)).2
          -- 14.3.5.3. mun:multiply-le x := −(x − c), y := |x − c|, c := K, from 7, 14.3.5.2
          have s14_3_5_3 : K * -(x - c) ≤ K * abs (x - c) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := -(x - c)) (y := abs (x - c)) (c := K) s14_3_5_2 s7)
          -- 14.3.5.4. calculation
          calc abs (G x - G c) = abs (G c - G x) := by exact (Parley.Stdlib.Numbers.AbsDifferenceSwap.abs_difference_swap (x := G x) (y := G c))
            _ ≤ (c - x) * K := s14_3_5_1
            _ = K * -(x - c) := by ring1
            _ ≤ K * abs (x - c) := s14_3_5_3
        · skip
          -- 14.3.5.5. inequalities, from C2
          have s14_3_5_5 : c < x := by linarith only [hC2]
          -- 14.3.5.6. inequalities
          have s14_3_5_6 : c ≤ x := by linarith only [s14_3_5_5]
          -- 14.3.5.7. lem:change-at-most, from H7, K2, K5, 13, 14.3.5.6
          have s14_3_5_7 : abs (G x - G c) ≤ (x - c) * K := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.ChangeAtMost.change_at_most (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) (G := G) (Set.mapsTo_univ _ _) hH7 (K := K) s13 (s := c) hK2 (t := x) hK5 s14_3_5_6)
          -- 14.3.5.8. mun:abs-bounds x := x − c
          have s14_3_5_8 : x - c ≤ abs (x - c) := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := x - c)).1
          -- 14.3.5.9. mun:multiply-le x := x − c, y := |x − c|, c := K, from 7, 14.3.5.8
          have s14_3_5_9 : K * (x - c) ≤ K * abs (x - c) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := x - c) (y := abs (x - c)) (c := K) s14_3_5_8 s7)
          -- 14.3.5.10. calculation
          calc abs (G x - G c) ≤ (x - c) * K := s14_3_5_7
            _ = K * (x - c) := by ring1
            _ ≤ K * abs (x - c) := s14_3_5_9
      -- 14.3.6. membership, from H6, K2, K5
      -- 14.3.7. transitivity, from 14.3.3, 14.3.5
      exact lt_of_le_of_lt s14_3_5 s14_3_3
    -- 14.4. exhibit, from 14.2, 14.3
    exact ⟨r, ⟨s14_2, s14_3⟩⟩
  -- 15. mun:subset-self
  have s15 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.Icc a b : Set ℝ)))
  -- 16. substitute
  have s16 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by
    have c1 : (Set.Icc a b : Set ℝ) = (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.Icc a b : Set ℝ)) (f := G) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact s15
    exact row1
  -- 17. def:continuous-on f := G, D := [a, b], from 14, 16
  exact ⟨s16, s14⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.RiseIsContinuous
