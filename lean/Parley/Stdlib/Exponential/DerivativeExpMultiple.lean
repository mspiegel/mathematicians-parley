module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.IntervalCentre
public import Parley.Stdlib.Derivatives.IntervalMember
public import Parley.Stdlib.Derivatives.IntervalShrinks
public import Parley.Stdlib.Exponential.ExpNearZero

/-! Written from corpus/stdlib/exponential.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Exponential.DerivativeExpMultiple

theorem derivative_exp_multiple (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH2 : Set.MapsTo h D (Set.univ : Set ℝ)) (s : ℝ) (c : ℝ) (r : ℝ) (hH6 : r > 0) (hH7 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D) (hH8 : ∀ x ∈ D, h x = Real.exp (s * x)) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - s * Real.exp (s * c)) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - s * Real.exp (s * c)) < ε)) := by
    intro ε
    intro hA1
    set E : ℝ := Real.exp (s * c) with hD1
    -- 1. mun:exp-positive x := s·c
    have s1 : Real.exp (s * c) > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := s * c))
    -- 2. substitute E = exp(s·c) (D1) into line 1
    have s2 : E > 0 := Eq.subst (motive := (fun t : ℝ => t > 0)) hD1.symm s1
    -- 3. inequalities
    have s3 : E ≥ 0 := by linarith only [s2]
    -- 4. mun:square-nonneg x := s
    have s4 : s ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := s))
    -- 5. mun:product-nonneg x := E, y := s², from 3, 4
    have s5 : E * s ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := E) (y := s ^ 2) s3 s4)
    set d : ℝ := 2 * (E * s ^ 2) + 1 with hD2
    -- 6. inequalities
    have s6 : 2 * (E * s ^ 2) ≥ 0 := by linarith only [s5]
    -- 7. inequalities, from D2, 6
    have s7 : d > 0 := by linarith only [s6, hD2]
    -- 8. mun:quotient-positive x := ε, y := d, from A1, 7
    have s8 : ε / d > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := d) hA1 s7)
    -- 9. inequalities
    have s9 : d ≠ 0 := ne_of_gt (by linarith only [s7])
    -- 10. mun:abs-nonneg x := s
    have s10 : abs s ≥ 0 := by
      have hI : abs s ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (s : ℂ))))
      exact hI
    set k : ℝ := 2 * (abs s + 1) with hD3
    -- 11. inequalities
    have s11 : 2 * abs s ≥ 0 := by linarith only [s10]
    -- 12. inequalities, from D3, 11
    have s12 : k > 0 := by linarith only [s11, hD3]
    -- 13. mun:quotient-positive x := 1, y := k, from 12
    have s13 : 1 / k > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := (1 : ℝ)) (y := k) (by norm_num) s12)
    -- 14. inequalities
    have s14 : k ≠ 0 := ne_of_gt (by linarith only [s12])
    set q : ℝ := min (1 / k) (ε / d) with hD4
    set m : ℝ := min r q with hD5
    -- 15. mun:lt-min z := 0, x := 1/k, y := ε/d, from D4, 8, 9, 13, 14
    have s15 : 0 < q := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := 1 / k) (y := ε / d))).mpr ⟨s13, s8⟩
    -- 16. mun:lt-min z := 0, x := r, y := q, from D5, H6, 15
    have s16 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := r) (y := q))).mpr ⟨hH6, s15⟩
    -- 17. mun:interval-shrinks a := c, p := r, from D5, H1, H7
    have s17 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D := by
      simp only [hD5] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Derivatives.IntervalShrinks.interval_shrinks (D := D) hH1 (a := c) (p := r) (q := q) hH7); push_cast at h; exact h)
    -- 18. substitute
    have s18 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D := by exact s17
      exact row1
    -- 19. mun:interval-centre a := c, δ := m, from 16
    have s19 : c ∈ (Set.Ioo (c - m) (c + m) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalCentre.interval_centre (a := c) (δ := m) s16)
    -- 20. mun:in-subset, from 17, 19
    have s20 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - m) (c + m) : Set ℝ)) (Y := D) (u := c) s17 s19)
    -- 21. instantiate x := c in H8, from 20
    have s21 : h c = Real.exp (s * c) := by exact (hH8 c s20)
    -- 22. substitute E = exp(s·c) (D1) into line 21
    have s22 : h c = E := Eq.subst (motive := (fun t : ℝ => h c = t)) hD1.symm s21
    -- 23. def:abs x := E, from 3
    have s23 : abs E = E := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := E)) s3
    -- 24. proof
    have s24 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < m → abs ((h x - h c) / (x - c) - s * Real.exp (s * c)) < ε := by
      intro x
      intro hA2
      -- 24.1. mun:interval-member a := c, δ := m, from A2
      have s24_1 : x ∈ (Set.Ioo (c - m) (c + m) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := m) hA2.2)
      -- 24.2. mun:in-subset, from 17, 24.1
      have s24_2 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - m) (c + m) : Set ℝ)) (Y := D) (u := x) s17 s24_1)
      -- 24.3. instantiate x := x in H8, from 24.2
      have s24_3 : h x = Real.exp (s * x) := by exact (hH8 x s24_2)
      set w : ℝ := x - c with hD6
      -- 24.4. mun:abs-positive x := w, from A2, D6
      have s24_4 : w ≠ 0 := by
        have hI : w ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (w : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 24.5. substitute w = x − c (D6) into A2
      have s24_5 : 0 < abs w := Eq.subst (motive := (fun t : ℝ => 0 < abs t)) hD6.symm hA2.1
      -- 24.6. inequalities
      have s24_6 : abs w ≠ 0 := ne_of_gt (by linarith only [s24_5])
      -- 24.7. mun:lt-min z := |w|, x := r, y := q, from A2, D5, D6
      have s24_7a : abs w < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs w) (x := r) (y := q))).mp hA2.2).1
      have s24_7b : abs w < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs w) (x := r) (y := q))).mp hA2.2).2
      -- 24.8. mun:lt-min z := |w|, x := 1/k, y := ε/d, from D4, 9, 14, 24.7
      have s24_8a : abs w < 1 / k := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs w) (x := 1 / k) (y := ε / d))).mp s24_7b).1
      have s24_8b : abs w < ε / d := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs w) (x := 1 / k) (y := ε / d))).mp s24_7b).2
      -- 24.9. inequalities
      have r281_1 : k ≠ 0 := by exact s14
      have s24_9 : abs w ≤ 1 / k := by linarith only [s24_8a]
      -- 24.10. inequalities
      have r287_1 : d ≠ 0 := by exact s9
      have s24_10 : abs w ≤ ε / d := by linarith only [s24_8b]
      -- 24.11. calculation
      have r293_1 : k ≠ 0 := by exact s14
      have s24_11 : k * abs w ≤ 1 := by
        calc k * abs w ≤ k * (1 / k) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := abs w) (y := 1 / k) (c := k) s24_9 s12)
          _ = 1 := by have hz1 : k ≠ 0 := r293_1; field
      -- 24.12. mun:abs-product x := s, y := w
      have s24_12 : abs (s * w) = abs s * abs w := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := s) (y := w))
      -- 24.13. algebra, from D3
      have s24_13 : k * abs w = 2 * (abs s * abs w) + 2 * abs w := by
        simp only [hD3] at ⊢
        ring1
      -- 24.14. inequalities
      have s24_14 : 2 * abs w > 0 := by linarith only [s24_5]
      -- 24.15. inequalities
      have s24_15 : 2 * (abs s * abs w) ≤ 2 * (abs s * abs w) + 2 * abs w := by linarith only [s24_14]
      -- 24.16. calculation
      have s24_16 : 2 * (abs s * abs w) ≤ 1 := by
        calc 2 * (abs s * abs w) ≤ 2 * (abs s * abs w) + 2 * abs w := s24_15
          _ = k * abs w := s24_13.symm
          _ ≤ 1 := s24_11
      -- 24.17. inequalities
      have s24_17 : abs s * abs w ≤ 1 / 2 := by linarith only [s24_16]
      -- 24.18. substitute |s·w| = |s|·|w| (line 24.12) into line 24.17
      have s24_18 : abs (s * w) ≤ 1 / 2 := Eq.subst (motive := (fun t : ℝ => t ≤ 1 / 2)) s24_12.symm s24_17
      -- 24.19. mun:exp-near-zero t := s·w, from 24.18
      have s24_19 : abs (Real.exp (s * w) - 1 - s * w) ≤ 2 * (s * w) ^ 2 := by exact (Parley.Stdlib.Exponential.ExpNearZero.exp_near_zero (t := s * w) s24_18)
      -- 24.20. calculation
      have s24_20 : h x = E * Real.exp (s * w) := by
        calc h x = Real.exp (s * x) := s24_3
          _ = Real.exp (s * c + s * w) := by
              simp only [hD6] at ⊢
              rw [show Real.exp (s * c + s * (x - c)) = Real.exp (s * x) by ring_nf]
          _ = Real.exp (s * c) * Real.exp (s * w) := by
              have hI : Real.exp (s * c + s * w) = Real.exp (s * c) * Real.exp (s * w) := by exact_mod_cast ((Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := (s : ℂ) * (c : ℂ)) (b := (s : ℂ) * (w : ℂ))))
              exact hI
          _ = E * Real.exp (s * w) := by simp (disch := omega) only [hD1]
      set u : ℝ := Real.exp (s * w) - 1 - s * w with hD7
      -- 24.21. calculation
      have r346_1 : x - c ≠ 0 := by exact s24_4
      have r346_2 : w ≠ 0 := by exact s24_4
      have s24_21 : (h x - h c) / (x - c) - s * Real.exp (s * c) = E * u / w := by
        calc (h x - h c) / (x - c) - s * Real.exp (s * c) = (E * Real.exp (s * w) - h c) / (x - c) - s * Real.exp (s * c) := congrArg (fun t : ℝ => (t - h c) / (x - c) - s * Real.exp (s * c)) s24_20
          _ = (E * Real.exp (s * w) - E) / (x - c) - s * Real.exp (s * c) := congrArg (fun t : ℝ => (E * Real.exp (s * w) - t) / (x - c) - s * Real.exp (s * c)) s22
          _ = (E * Real.exp (s * w) - E) / w - s * Real.exp (s * c) := by simp (disch := omega) only [hD6]
          _ = (E * Real.exp (s * w) - E) / w - s * E := by simp (disch := omega) only [hD1]
          _ = E * (Real.exp (s * w) - 1 - s * w) / w := by have hz1 : w ≠ 0 := r346_2; field
          _ = E * u / w := by simp (disch := omega) only [hD7]
      -- 24.22. mun:abs-square x := w
      have s24_22 : abs w ^ 2 = w ^ 2 := by exact (Parley.Items.Stdlib.Numbers.mun_abs_square (x := w))
      -- 24.23. calculation
      have s24_23 : abs (E * u) ≤ 2 * (E * s ^ 2) * abs w ^ 2 := by
        calc abs (E * u) = abs E * abs u := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := E) (y := u))
          _ = E * abs u := congrArg (fun t : ℝ => t * abs u) s23
          _ ≤ E * (2 * (s * w) ^ 2) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := abs u) (y := 2 * (s * w) ^ 2) (c := E) s24_19 s2)
          _ = 2 * (E * s ^ 2) * w ^ 2 := by ring1
          _ = 2 * (E * s ^ 2) * abs w ^ 2 := congrArg (fun t : ℝ => 2 * (E * s ^ 2) * t) s24_22.symm
      -- 24.24. calculation
      have r368_1 : abs w ≠ 0 := by exact s24_6
      have s24_24 : abs (E * u / w) ≤ 2 * (E * s ^ 2) * abs w := by
        calc abs (E * u / w) = abs (E * u) / abs w := by exact (Parley.Items.Stdlib.Numbers.mun_abs_quotient (x := E * u) (y := w) s24_4)
          _ ≤ 2 * (E * s ^ 2) * abs w ^ 2 / abs w := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := abs (E * u)) (y := 2 * (E * s ^ 2) * abs w ^ 2) (c := abs w) s24_23 s24_5)
          _ = 2 * (E * s ^ 2) * abs w := by have hz1 : abs w ≠ 0 := r368_1; field
      -- 24.25. inequalities
      have s24_25 : 2 * (E * s ^ 2) * abs w < 2 * (E * s ^ 2) * abs w + abs w := by linarith only [s24_5]
      -- 24.26. algebra, from D2
      have s24_26 : 2 * (E * s ^ 2) * abs w + abs w = d * abs w := by
        simp only [hD2] at ⊢
        ring1
      -- 24.27. calculation
      have s24_27 : 2 * (E * s ^ 2) * abs w < d * abs w := by
        calc 2 * (E * s ^ 2) * abs w < 2 * (E * s ^ 2) * abs w + abs w := s24_25
          _ = d * abs w := s24_26
      -- 24.28. calculation
      have r388_1 : d ≠ 0 := by exact s9
      have s24_28 : d * abs w ≤ ε := by
        calc d * abs w ≤ d * (ε / d) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := abs w) (y := ε / d) (c := d) s24_10 s7)
          _ = ε := by have hz1 : d ≠ 0 := r388_1; field
      -- 24.29. calculation
      have r394_1 : w ≠ 0 := by exact s24_4
      have r394_2 : x - c ≠ 0 := by exact s24_4
      calc abs ((h x - h c) / (x - c) - s * Real.exp (s * c)) = abs (E * u / w) := congrArg (fun t : ℝ => abs t) s24_21
        _ ≤ 2 * (E * s ^ 2) * abs w := s24_24
        _ < d * abs w := s24_27
        _ ≤ ε := s24_28
    -- 25. exhibit, from 16, 18, 24
    exact ⟨m, ⟨⟨s16, s18⟩, s24⟩⟩
  -- the suffices line. def:has-derivative f := h, L := s·exp(s·c), from G
  exact hG

end Parley.Stdlib.Exponential.DerivativeExpMultiple
