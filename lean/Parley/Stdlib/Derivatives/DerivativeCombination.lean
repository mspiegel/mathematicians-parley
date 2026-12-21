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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ProductClose

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeCombination

theorem derivative_combination (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH4 : Set.MapsTo h D (Set.univ : Set ℝ)) (c : ℝ) (hH5 : c ∈ D) (p : ℝ) (q : ℝ) (L : ℝ) (M : ℝ) (hH10 : ∀ x ∈ D, h x = p * f x - q * g x) (hH11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (hH12 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - (p * L - q * M)) < ε))) := by
  -- 1. mun:in-subset, from H1, H5
  -- 2. mun:function-domain, from H2
  have s2 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 3. mun:function-domain, from H4
  have s3 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 4. D1, from H11
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH11
  -- 5. D1 f := g, L := M, from H12
  have s5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < ε)) := hH12
  -- 6. instantiate x := c in H10, from H5
  have s6 : h c = p * f c - q * g c := by exact (hH10 c hH5)
  -- 7. algebra
  have s7 : p - p = 0 := by ring1
  -- 8. calculation
  have s8 : abs (p - p) = 0 := by
    calc abs (p - p) = abs 0 := congrArg (fun t : ℝ => abs t) s7
      _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
  -- 9. algebra
  have s9 : q - q = 0 := by ring1
  -- 10. calculation
  have s10 : abs (q - q) = 0 := by
    calc abs (q - q) = abs 0 := congrArg (fun t : ℝ => abs t) s9
      _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
  -- 11. proof
  have s11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - (p * L - q * M)) < ε)) := by
    intro ε
    intro hK2
    -- 11.1. inequalities
    have s11_1 : ε / 2 > 0 := by linarith only [hK2]
    -- 11.2. thm:product-close a := p, b := L, ε := ε/2, from 11.1
    have s11_2 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - p) < η ∧ abs (v - L) < η → abs (u * v - p * L) < ε / 2) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := p) (b := L) (ε := ε / 2) s11_1)
    -- 11.3. obtain r from line 11.2
    obtain ⟨r, ⟨s11_3a, s11_3b⟩⟩ := s11_2
    -- 11.4. thm:product-close a := q, b := M, ε := ε/2, from 11.1
    have s11_4 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - q) < η ∧ abs (v - M) < η → abs (u * v - q * M) < ε / 2) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := q) (b := M) (ε := ε / 2) s11_1)
    -- 11.5. obtain t from line 11.4
    obtain ⟨t, ⟨s11_5a, s11_5b⟩⟩ := s11_4
    -- 11.6. restate 11.3
    have s11_6 : ∀ u : ℝ, ∀ v : ℝ, abs (u - p) < r ∧ abs (v - L) < r → abs (u * v - p * L) < ε / 2 := by exact s11_3b
    -- 11.7. restate 11.5
    have s11_7 : ∀ u : ℝ, ∀ v : ℝ, abs (u - q) < t ∧ abs (v - M) < t → abs (u * v - q * M) < ε / 2 := by exact s11_5b
    -- 11.8. transitivity, from 8, 11.3
    have s11_8 : abs (p - p) < r := by exact Eq.trans_lt s8 s11_3a
    -- 11.9. transitivity, from 10, 11.5
    have s11_9 : abs (q - q) < t := by exact Eq.trans_lt s10 s11_5a
    -- 11.10. instantiate ε := r in line 4, from 11.3
    have s11_10 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < r) := by exact (s4 r s11_3a)
    -- 11.11. obtain d from line 11.10
    obtain ⟨d, ⟨⟨s11_11a, s11_11b⟩, s11_11c⟩⟩ := s11_10
    -- 11.12. instantiate ε := t in line 5, from 11.5
    have s11_12 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < t) := by exact (s5 t s11_5a)
    -- 11.13. obtain e from line 11.12
    obtain ⟨e, ⟨⟨s11_13a, s11_13b⟩, s11_13c⟩⟩ := s11_12
    set s : ℝ := min d e with hD6
    -- 11.14. mun:lt-min z := 0, x := d, y := e, from D6, 11.11, 11.13
    have s11_14 : 0 < s := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := d) (y := e))).mpr ⟨s11_11a, s11_13a⟩
    -- 11.15. proof
    have s11_15 : ∀ y ∈ (Set.Ioo (c - s) (c + s) : Set ℝ), y ∈ (Set.Ioo (c - d) (c + d) : Set ℝ) := by
      intro y hK3
      -- 11.15.1. def:open-interval a := c − s, b := c + s, from K3
      have s11_15_1a : c - s < y := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := y) (a := c - s) (b := c + s))).mp hK3).1.2
      have s11_15_1b : y < c + s := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := y) (a := c - s) (b := c + s))).mp hK3).2
      -- 11.15.2. mun:abs-difference-lt x := y, δ := s, from 1, 11.15.1
      have s11_15_2 : abs (y - c) < s := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := y) (c := c) (δ := s))).mpr ⟨s11_15_1a, s11_15_1b⟩
      -- 11.15.3. mun:lt-min z := |y − c|, x := d, y := e, from D6, 11.15.2
      have s11_15_3a : abs (y - c) < d := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (y - c)) (x := d) (y := e))).mp s11_15_2).1
      have s11_15_3b : abs (y - c) < e := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (y - c)) (x := d) (y := e))).mp s11_15_2).2
      -- 11.15.4. mun:abs-difference-lt x := y, δ := d, from 1, 11.15.3
      have s11_15_4 : c - d < y ∧ y < c + d := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := y) (c := c) (δ := d))).mp s11_15_3a).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := y) (c := c) (δ := d))).mp s11_15_3a).2⟩
      -- 11.15.5. def:open-interval a := c − d, b := c + d, from 11.15.4
      exact ((Parley.Items.Stdlib.Calculus.def_open_interval (x := y) (a := c - d) (b := c + d))).mpr ⟨⟨by trivial, s11_15_4.1⟩, s11_15_4.2⟩
    -- 11.16. def:subset, from 11.15
    have s11_16 : (Set.Ioo (c - s) (c + s) : Set ℝ) ⊆ (Set.Ioo (c - d) (c + d) : Set ℝ) := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (c - s) (c + s) : Set ℝ)) (Y := (Set.Ioo (c - d) (c + d) : Set ℝ)))).mpr s11_15
    -- 11.17. substitute
    have s11_17 : (Set.Ioo (c - d) (c + d) : Set ℝ) ⊆ D := by
      have c1 : D = D := congrArg (fun u : Set ℝ => u) s2
      have row1 : (Set.Ioo (c - d) (c + d) : Set ℝ) ⊆ D := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (c - d) (c + d) : Set ℝ) ⊆ u)) c1 s11_11b
      have c2 : D = D := congrArg (fun u : Set ℝ => u) s3.symm
      have row2 : (Set.Ioo (c - d) (c + d) : Set ℝ) ⊆ D := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (c - d) (c + d) : Set ℝ) ⊆ u)) c2 row1
      exact row2
    -- 11.18. mun:subset-transitive, from 11.16, 11.17
    have s11_18 : (Set.Ioo (c - s) (c + s) : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (c - s) (c + s) : Set ℝ)) (Y := (Set.Ioo (c - d) (c + d) : Set ℝ)) (Z := D) s11_16 s11_17)
    -- 11.19. proof
    have s11_19 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < s → abs ((h x - h c) / (x - c) - (p * L - q * M)) < ε := by
      intro x
      intro hK5
      -- 11.19.1. mun:lt-min z := |x − c|, x := d, y := e, from D6, K5
      have s11_19_1a : abs (x - c) < d := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := d) (y := e))).mp hK5.2).1
      have s11_19_1b : abs (x - c) < e := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := d) (y := e))).mp hK5.2).2
      -- 11.19.2. join K5, 11.19.1
      have s11_19_2 : 0 < abs (x - c) ∧ abs (x - c) < d := ⟨hK5.1, s11_19_1a⟩
      -- 11.19.3. join K5, 11.19.1
      have s11_19_3 : 0 < abs (x - c) ∧ abs (x - c) < e := ⟨hK5.1, s11_19_1b⟩
      -- 11.19.4. mun:abs-difference-lt δ := d, from 1, 11.19.1
      have s11_19_4 : c - d < x ∧ x < c + d := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := d))).mp s11_19_1a).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := d))).mp s11_19_1a).2⟩
      -- 11.19.5. def:open-interval a := c − d, b := c + d, from 11.19.4
      have s11_19_5 : x ∈ (Set.Ioo (c - d) (c + d) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := c - d) (b := c + d))).mpr ⟨⟨by trivial, s11_19_4.1⟩, s11_19_4.2⟩
      -- 11.19.6. mun:in-subset, from 11.11, 11.19.5
      have s11_19_6 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - d) (c + d) : Set ℝ)) (Y := D) (u := x) s11_11b s11_19_5)
      -- 11.19.7. substitute
      have s11_19_7 : x ∈ D := by
        have c1 : D = D := congrArg (fun u : Set ℝ => u) s2
        have row1 : x ∈ D := Eq.subst (motive := (fun u : Set ℝ => x ∈ u)) c1 s11_19_6
        exact row1
      -- 11.19.8. mun:abs-positive x := x − c, from K5, 1
      have s11_19_8 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hK5.1))
        exact hI
      -- 11.19.9. instantiate x := x in line 11.11, from 11.19.2
      have s11_19_9 : abs ((f x - f c) / (x - c) - L) < r := by exact (s11_11c x s11_19_2)
      -- 11.19.10. instantiate x := x in line 11.13, from 11.19.3
      have s11_19_10 : abs ((g x - g c) / (x - c) - M) < t := by exact (s11_13c x s11_19_3)
      -- 11.19.11. instantiate u := p, v := (f(x) − f(c))/(x − c) in line 11.6, from 11.8, 11.19.9
      have r4340_2 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_11 : abs (p * ((f x - f c) / (x - c)) - p * L) < ε / 2 := by exact (s11_6 p ((f x - f c) / (x - c)) ⟨s11_8, s11_19_9⟩)
      -- 11.19.12. instantiate u := q, v := (g(x) − g(c))/(x − c) in line 11.7, from 11.9, 11.19.10
      have r4345_2 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_12 : abs (q * ((g x - g c) / (x - c)) - q * M) < ε / 2 := by exact (s11_7 q ((g x - g c) / (x - c)) ⟨s11_9, s11_19_10⟩)
      -- 11.19.13. mun:abs-difference-lt x := p·((f(x) − f(c))/(x − c)), c := p·L, δ := ε/2, from 11.19.11
      have r4350_2 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_13 : p * L - ε / 2 < p * ((f x - f c) / (x - c)) ∧ p * ((f x - f c) / (x - c)) < p * L + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := p * ((f x - f c) / (x - c))) (c := p * L) (δ := ε / 2))).mp s11_19_11).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := p * ((f x - f c) / (x - c))) (c := p * L) (δ := ε / 2))).mp s11_19_11).2⟩
      -- 11.19.14. mun:abs-difference-lt x := q·((g(x) − g(c))/(x − c)), c := q·M, δ := ε/2, from 11.19.12
      have r4355_2 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_14 : q * M - ε / 2 < q * ((g x - g c) / (x - c)) ∧ q * ((g x - g c) / (x - c)) < q * M + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := q * ((g x - g c) / (x - c))) (c := q * M) (δ := ε / 2))).mp s11_19_12).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := q * ((g x - g c) / (x - c))) (c := q * M) (δ := ε / 2))).mp s11_19_12).2⟩
      -- 11.19.15. inequalities
      have r4360_4 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_15 : -(q * M) - ε / 2 < -(q * ((g x - g c) / (x - c))) := by linarith only [s11_19_14.2]
      -- 11.19.16. inequalities
      have r4369_4 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_16 : -(q * ((g x - g c) / (x - c))) < -(q * M) + ε / 2 := by linarith only [s11_19_14.1]
      -- 11.19.17. inequalities, from 11.19.13, 11.19.15
      have r4378_6 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_17 : p * L - q * M - ε < p * ((f x - f c) / (x - c)) - q * ((g x - g c) / (x - c)) := by linarith only [s11_19_13.1, s11_19_15]
      -- 11.19.18. inequalities, from 11.19.13, 11.19.16
      have r4387_6 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_18 : p * ((f x - f c) / (x - c)) - q * ((g x - g c) / (x - c)) < p * L - q * M + ε := by linarith only [s11_19_13.2, s11_19_16]
      -- 11.19.19. join 11.19.17, 11.19.18
      have s11_19_19 : p * L - q * M - ε < p * ((f x - f c) / (x - c)) - q * ((g x - g c) / (x - c)) ∧ p * ((f x - f c) / (x - c)) - q * ((g x - g c) / (x - c)) < p * L - q * M + ε := ⟨s11_19_17, s11_19_18⟩
      -- 11.19.20. mun:abs-difference-lt x := p·((f(x) − f(c))/(x − c)) − q·((g(x) − g(c))/(x − c)), c := p·L − q·M, δ := ε, from 11.19.19
      have r4399_2 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_20 : abs (p * ((f x - f c) / (x - c)) - q * ((g x - g c) / (x - c)) - (p * L - q * M)) < ε := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := p * ((f x - f c) / (x - c)) - q * ((g x - g c) / (x - c))) (c := p * L - q * M) (δ := ε))).mpr ⟨s11_19_19.1, s11_19_19.2⟩
      -- 11.19.21. instantiate x := x in H10, from 11.19.7
      have s11_19_21 : h x = p * f x - q * g x := by exact (hH10 x s11_19_7)
      -- 11.19.22. calculation
      have r4407_6 : x - c ≠ 0 := by exact s11_19_8
      have s11_19_22 : (h x - h c) / (x - c) = p * ((f x - f c) / (x - c)) - q * ((g x - g c) / (x - c)) := by
        calc (h x - h c) / (x - c) = (p * f x - q * g x - h c) / (x - c) := congrArg (fun u : ℝ => (u - h c) / (x - c)) s11_19_21
          _ = (p * f x - q * g x - (p * f c - q * g c)) / (x - c) := congrArg (fun u : ℝ => (p * f x - q * g x - u) / (x - c)) s6
          _ = p * ((f x - f c) / (x - c)) - q * ((g x - g c) / (x - c)) := by have hz1 : x - c ≠ 0 := r4407_6; field
      -- 11.19.23. calculation
      have r4419_1 : x - c ≠ 0 := by exact s11_19_8
      calc abs ((h x - h c) / (x - c) - (p * L - q * M)) = abs (p * ((f x - f c) / (x - c)) - q * ((g x - g c) / (x - c)) - (p * L - q * M)) := congrArg (fun u : ℝ => abs (u - (p * L - q * M))) s11_19_22
        _ < ε := s11_19_20
    -- 11.20. exhibit, from 11.14, 11.18, 11.19
    exact ⟨s, ⟨⟨s11_14, s11_18⟩, s11_19⟩⟩
  -- 12. D1 f := h, L := p·L − q·M, from 11
  exact s11

end Parley.Stdlib.Derivatives.DerivativeCombination
