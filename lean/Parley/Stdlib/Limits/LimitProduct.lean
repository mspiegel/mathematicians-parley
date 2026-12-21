module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.BoundedTimesSmall
public import Parley.Stdlib.Limits.LimitBoundedNear
public import Parley.Stdlib.Limits.PuncturedIntervalInBoth
public import Parley.Stdlib.Limits.PuncturedIntervalMember
public import Parley.Stdlib.Limits.PuncturedIntervalShrinks

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitProduct

theorem limit_product (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (a : ℝ) (L : ℝ) (M : ℝ) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - M) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs ((f * g) x - L * M) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs ((f * g) x - L * M) < ε)) := by
    intro ε
    intro hA1
    -- 1. mun:abs-nonneg x := L
    have s1 : abs L ≥ 0 := by
      have hI : abs L ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (L : ℂ))))
      exact hI
    set s : ℝ := abs L + 1 with hD2
    -- 2. inequalities, from D2, 1
    have s2 : s > 0 := by linarith only [s1, hD2]
    -- 3. mun:abs-nonneg x := M
    have s3 : abs M ≥ 0 := by
      have hI : abs M ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (M : ℂ))))
      exact hI
    set t : ℝ := abs M + 1 with hD3
    -- 4. inequalities, from D3, 3
    have s4 : t > 0 := by linarith only [s3, hD3]
    -- 5. inequalities, from D3
    have s5 : abs M < t := by linarith only [hD3]
    -- 6. inequalities
    have s6 : 2 * s > 0 := by linarith only [s2]
    -- 7. mun:quotient-positive x := ε, y := 2·s, from A1, 6
    have s7 : ε / (2 * s) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := 2 * s) hA1 s6)
    -- 8. inequalities
    have s8 : 2 * t > 0 := by linarith only [s4]
    -- 9. mun:quotient-positive x := ε, y := 2·t, from A1, 8
    have s9 : ε / (2 * t) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := 2 * t) hA1 s8)
    -- 10. thm:limit-bounded-near, from H1, H8
    have s10 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x) < abs L + 1) := by exact (Parley.Stdlib.Limits.LimitBoundedNear.limit_bounded_near (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (a := a) (L := L) hH8)
    -- 11. obtain r from line 10
    obtain ⟨r, ⟨s11a, s11b⟩⟩ := s10
    -- 12. def:limit, from H8
    have s12 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε)) := hH8
    -- 13. def:limit f := g, L := M, from H9
    have s13 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - M) < ε)) := hH9
    -- 14. instantiate ε := ε/(2·t) in line 12, from 9
    have r756_1 : 2 * t ≠ 0 := ne_of_gt (by linarith only [s8])
    have s14 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε / (2 * t)) := by exact (s12 (ε / (2 * t)) s9)
    -- 15. instantiate ε := ε/(2·s) in line 13, from 7
    have r760_1 : 2 * s ≠ 0 := ne_of_gt (by linarith only [s6])
    have s15 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - M) < ε / (2 * s)) := by exact (s13 (ε / (2 * s)) s7)
    -- 16. obtain p from line 14
    obtain ⟨p, ⟨⟨s16a, s16b⟩, s16c⟩⟩ := s14
    -- 17. obtain q from line 15
    obtain ⟨q, ⟨⟨s17a, s17b⟩, s17c⟩⟩ := s15
    -- 18. substitute
    have s18 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ u)) c1 s16b
      exact row1
    -- 19. substitute
    have s19 : (Set.Ioo (a - q) (a + q) : Set ℝ) \ ({a} : Set ℝ) ⊆ E := by
      have c1 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (a - q) (a + q) : Set ℝ) \ ({a} : Set ℝ) ⊆ E := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (a - q) (a + q) : Set ℝ) \ ({a} : Set ℝ) ⊆ u)) c1 s17b
      exact row1
    set n : ℝ := min p q with hD4
    -- 20. mun:lt-min z := 0, x := p, y := q, from D4, 16, 17
    have s20 : 0 < n := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s16a, s17a⟩
    set m : ℝ := min n r with hD5
    -- 21. mun:lt-min z := 0, x := n, y := r, from D5, 11, 20
    have s21 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := n) (y := r))).mpr ⟨s20, s11a⟩
    -- 22. mun:punctured-interval-in-both, from D4, 18, 19
    have s22 : (Set.Ioo (a - n) (a + n) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := by
      simp only [hD4] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Limits.PuncturedIntervalInBoth.punctured_interval_in_both (D := D) (E := E) (a := a) (p := p) (q := q) s18 s19); push_cast at h; exact h)
    -- 23. mun:punctured-interval-shrinks D := D ∩ E, p := n, q := r, from D5, 22
    have s23 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := by
      simp only [hD5] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Limits.PuncturedIntervalShrinks.punctured_interval_shrinks (D := D ∩ E) (a := a) (p := n) (q := r) s22); push_cast at h; exact h)
    -- 24. substitute
    have s24 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ u ∩ E)) c1 s23
      have c2 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row2 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ u)) c2 row1
      have c3 : D ∩ E = D ∩ E := by exact (Parley.Items.Stdlib.Functions.mun_function_product_domain (X := D) (f := f) (Y := E) (g := g)).symm
      have row3 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ u)) c3 row2
      exact row3
    -- 25. restate 16
    have s25 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < p → abs (f x - L) < ε / (2 * t) := by exact s16c
    -- 26. restate 17
    have s26 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < q → abs (g x - M) < ε / (2 * s) := by exact s17c
    -- 27. proof
    have s27 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < m → abs ((f * g) x - L * M) < ε := by
      intro x
      intro hA2
      -- 27.1. mun:lt-min z := |x − a|, x := n, y := r, from A2, D5
      have s27_1a : abs (x - a) < n := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := n) (y := r))).mp hA2.2).1
      have s27_1b : abs (x - a) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := n) (y := r))).mp hA2.2).2
      -- 27.2. mun:lt-min z := |x − a|, x := p, y := q, from D4, 27.1
      have s27_2a : abs (x - a) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := q))).mp s27_1a).1
      have s27_2b : abs (x - a) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := q))).mp s27_1a).2
      -- 27.3. mun:punctured-interval-member δ := m, from A2
      have s27_3 : x ∈ (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := a) (δ := m) hA2)
      -- 27.4. mun:in-subset, from 23, 27.3
      have s27_4 : x ∈ D ∩ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ)) (Y := D ∩ E) (u := x) s23 s27_3)
      -- 27.5. def:intersection, from 27.4
      have s27_5a : x ∈ D := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := x))).mp s27_4).1
      have s27_5b : x ∈ E := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := x))).mp s27_4).2
      -- 27.6. instantiate x := x in line 11, from A2, 27.1, 27.5
      have s27_6 : abs (f x) < abs L + 1 := by exact (s11b x s27_5a ⟨hA2.1, s27_1b⟩)
      -- 27.7. substitute s = |L| + 1 (D2) into line 27.6
      have s27_7 : abs (f x) < s := Eq.subst (motive := (fun u : ℝ => abs (f x) < u)) hD2.symm s27_6
      -- 27.8. instantiate x := x in line 25, from A2, 27.2
      have r839_1 : 2 * t ≠ 0 := ne_of_gt (by linarith only [s8])
      have s27_8 : abs (f x - L) < ε / (2 * t) := by exact (s25 x ⟨hA2.1, s27_2a⟩)
      -- 27.9. instantiate x := x in line 26, from A2, 27.2
      have r843_1 : 2 * s ≠ 0 := ne_of_gt (by linarith only [s6])
      have s27_9 : abs (g x - M) < ε / (2 * s) := by exact (s26 x ⟨hA2.1, s27_2b⟩)
      -- 27.10. calculation
      have r847_3 : 2 * s ≠ 0 := ne_of_gt (by linarith only [s6])
      have s27_10 : abs (f x * (g x - M)) < ε / 2 := by
        calc abs (f x * (g x - M)) < s * (ε / (2 * s)) := by exact (Parley.Stdlib.Limits.BoundedTimesSmall.bounded_times_small (C := f x) (u := g x - M) (K := s) (d := ε / (2 * s)) s2 s27_7 s27_9)
          _ = ε / 2 := by have hz1 : s ≠ 0 := right_ne_zero_of_mul r847_3; field
      -- 27.11. calculation
      have r855_2 : 2 * t ≠ 0 := ne_of_gt (by linarith only [s8])
      have s27_11 : abs (M * (f x - L)) < ε / 2 := by
        calc abs (M * (f x - L)) < t * (ε / (2 * t)) := by exact (Parley.Stdlib.Limits.BoundedTimesSmall.bounded_times_small (C := M) (u := f x - L) (K := t) (d := ε / (2 * t)) s4 s5 s27_8)
          _ = ε / 2 := by have hz1 : t ≠ 0 := right_ne_zero_of_mul r855_2; field
      -- 27.12. algebra
      have s27_12 : f x * g x - L * M = f x * (g x - M) + M * (f x - L) := by ring1
      -- 27.13. inequalities, from 27.10, 27.11
      have s27_13 : abs (f x * (g x - M)) + abs (M * (f x - L)) < ε / 2 + ε / 2 := by linarith only [s27_10, s27_11]
      -- 27.14. calculation
      have s27_14 : abs (f x * g x - L * M) < ε := by
        calc abs (f x * g x - L * M) = abs (f x * (g x - M) + M * (f x - L)) := congrArg (fun u : ℝ => abs u) s27_12
          _ ≤ abs (f x * (g x - M)) + abs (M * (f x - L)) := by exact (Parley.Items.Stdlib.Numbers.thm_triangle_inequality (a := f x * (g x - M)) (b := M * (f x - L)))
          _ < ε / 2 + ε / 2 := s27_13
          _ = ε := by ring1
      -- 27.15. substitute
      have c1 : f x * g x = (f * g) x := by exact (Parley.Items.Stdlib.Functions.mun_function_product_value (f := f) (g := g) (X := D) (Y := E) (x := x) s27_5a s27_5b).symm
      have row1 : abs ((f * g) x - L * M) < ε := Eq.subst (motive := (fun u : ℝ => abs (u - L * M) < ε)) c1 s27_14
      exact row1
    -- 28. exhibit, from 21, 24, 27
    exact ⟨m, ⟨⟨s21, s24⟩, s27⟩⟩
  -- the suffices line. def:limit f := f·g, L := L·M, from G
  exact hG

end Parley.Stdlib.Limits.LimitProduct
