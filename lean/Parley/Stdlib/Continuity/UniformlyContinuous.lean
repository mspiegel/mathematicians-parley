module

public import Batteries.Tactic.Init
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.NearOneNumber
public import Parley.Stdlib.Numbers.AbsDifferenceSwap

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.UniformlyContinuous

theorem uniformly_continuous (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (ε : ℝ) (hH7 : ε > 0) :
    (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), abs (x - y) < δ → abs (f x - f y) < ε)) := by
  set! S : Set ℝ := {t ∈ (Set.Icc a b : Set ℝ) | ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ t ∧ y ≤ t) ∧ abs (x - y) < δ → abs (f x - f y) < ε)} with hD3
  -- 1. mun:interval-real
  have s1 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 2. def:interval x := a, from H3
  have r2606_1 : a ≤ a := by linarith
  have s2 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r2606_1⟩, hH3⟩
  -- 3. proof
  have s3 : ∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ a ∧ y ≤ a) ∧ abs (x - y) < 1 → abs (f x - f y) < ε := by
    intro x hK1
    intro y hK2
    intro hK3
    -- 3.1. def:interval, from K1
    have s3_1 : a ≤ x := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hK1).1.2
    -- 3.2. def:interval x := y, from K2
    have s3_2 : a ≤ y := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := y) (a := a) (b := b))).mp hK2).1.2
    -- 3.3. restate K3
    have s3_3 : x ≤ a := by exact hK3.1.1
    -- 3.4. restate K3
    have s3_4 : y ≤ a := by exact hK3.1.2
    -- 3.5. antisymmetry, from 3.1, 3.3
    have s3_5 : x = a := le_antisymm s3_3 s3_1
    -- 3.6. antisymmetry, from 3.2, 3.4
    have s3_6 : y = a := le_antisymm s3_4 s3_2
    -- 3.7. algebra
    have s3_7 : f a - f a = 0 := by ring1
    -- 3.8. calculation
    have s3_8 : abs (f x - f y) = 0 := by
      calc abs (f x - f y) = abs (f a - f y) := congrArg (fun t : ℝ => abs (f t - f y)) s3_5
        _ = abs (f a - f a) := congrArg (fun t : ℝ => abs (f a - f t)) s3_6
        _ = abs 0 := congrArg (fun t : ℝ => abs t) s3_7
        _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
    -- 3.9. transitivity, from H7, 3.8
    exact Eq.trans_lt s3_8.symm.symm hH7
  -- 4. exhibit, from 3
  have s4 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ a ∧ y ≤ a) ∧ abs (x - y) < δ → abs (f x - f y) < ε) := ⟨(1 : ℝ), ⟨by norm_num, s3⟩⟩
  -- 5. def:set-builder u := a, from D3, 2, 4
  have s5 : a ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ t ∧ y ≤ t) ∧ abs (x - y) < δ → abs (f x - f y) < ε))) (X := (Set.Icc a b : Set ℝ)) (u := a))).mpr ⟨s2, s4⟩
  -- 6. mun:set-builder-subset, from D3
  have s6 : S ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun t : ℝ => ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ t ∧ y ≤ t) ∧ abs (x - y) < δ → abs (f x - f y) < ε))) (X := (Set.Icc a b : Set ℝ)))
  -- 7. mun:subset-transitive X := S, Y := [a, b], Z := ℝ, from 1, 6
  have s7 : S ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := S) (Y := (Set.Icc a b : Set ℝ)) (Z := (Set.univ : Set ℝ)) s6 s1)
  -- 8. proof
  have s8 : ∀ s ∈ S, s ≤ b := by
    intro s hK4
    -- 8.1. def:set-builder, from D3, K4
    have s8_1 : s ∈ (Set.Icc a b : Set ℝ) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ t ∧ y ≤ t) ∧ abs (x - y) < δ → abs (f x - f y) < ε))) (X := (Set.Icc a b : Set ℝ)) (u := s))).mp hK4).1
    -- 8.2. def:interval, from 8.1
    exact (((Parley.Items.Stdlib.Calculus.def_interval (x := s) (a := a) (b := b))).mp s8_1).2
  -- 9. def:upper-bound, from 8
  have s9 : ∀ s ∈ S, s ≤ b := s8
  -- 10. obtain c: axi:completeness, from 5, 7, 9
  obtain ⟨c, s10⟩ := (Parley.Items.Stdlib.Calculus.axi_completeness (S := S) s7 ⟨a, s5, trivial⟩ ⟨b, s9⟩)
  -- 11. def:least-upper-bound, from 10
  have s11a : ∀ s ∈ S, s ≤ c := s10.1
  have s11b : ∀ u : ℝ, (∀ s ∈ S, s ≤ u) → c ≤ u := s10.2
  -- 12. def:upper-bound, from 11
  have s12 : ∀ s ∈ S, s ≤ c := s11a
  -- 13. instantiate s := a in line 12, from 5
  have s13 : a ≤ c := by exact (s12 a s5)
  -- 14. instantiate u := b in line 11, from 9
  have s14 : c ≤ b := by exact (s11b b s9)
  -- 15. def:interval x := c, from 13, 14
  have s15 : c ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := c) (a := a) (b := b))).mpr ⟨⟨by trivial, s13⟩, s14⟩
  -- 16. D2 D := [a, b], from H5
  have s16 : ∀ y ∈ (Set.Icc a b : Set ℝ), ∀ η : ℝ, η > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - y) < δ → abs (f x - f y) < η)) := hH5.2
  -- 17. mun:quotient-positive x := ε, y := 2, from H7
  have s17 : ε / 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := (2 : ℝ)) hH7 (by norm_num))
  -- 18. instantiate y := c, η := ε/2 in line 16, from 15, 17
  have s18 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε / 2) := by exact (s16 c s15 (ε / 2) s17)
  -- 19. obtain d from line 18
  obtain ⟨d, ⟨s19a, s19b⟩⟩ := s18
  -- 20. mun:quotient-positive x := d, y := 2, from 19
  have s20 : d / 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := d) (y := (2 : ℝ)) s19a (by norm_num))
  -- 21. inequalities
  have s21 : c - d / 2 < c := by linarith only [s20]
  -- 22. contradiction
  have s22 : ∃ s ∈ S, c - d / 2 < s := by
    by_contra hS1
    -- 22.1. proof
    have s22_1 : ∀ s ∈ S, s ≤ c - d / 2 := by
      intro s hK5
      by_contra hS2
      -- 22.1.1. mun:in-subset, from K5, 7
      -- 22.1.2. inequalities, from S2, 22.1.1
      have s22_1_2 : c - d / 2 < s := by linarith only [hS2]
      -- 22.1.3. exhibit, from K5, 22.1.2
      have s22_1_3 : ∃ s ∈ S, c - d / 2 < s := ⟨s, hK5, s22_1_2⟩
      exact hS1 s22_1_3
    -- 22.2. def:upper-bound, from 22.1
    have s22_2 : ∀ s ∈ S, s ≤ c - d / 2 := s22_1
    -- 22.3. instantiate u := c − d/2 in line 11, from 22.2
    have s22_3 : c ≤ c - d / 2 := by exact (s11b (c - d / 2) s22_2)
    -- 22.4. inequalities, from 21
    have s22_4 : ¬ c ≤ c - d / 2 := by linarith only [s21]
    exact s22_4 s22_3
  -- 23. obtain s from line 22
  obtain ⟨s, s23a, s23b⟩ := s22
  -- 24. mun:in-subset, from 7, 23
  -- 25. def:set-builder, from D3, 23
  have s25 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ s ∧ y ≤ s) ∧ abs (x - y) < δ → abs (f x - f y) < ε) := by
    have hI : ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ s ∧ y ≤ s) ∧ abs (x - y) < δ → abs (f x - f y) < ε) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ t ∧ y ≤ t) ∧ abs (x - y) < δ → abs (f x - f y) < ε))) (X := (Set.Icc a b : Set ℝ)) (u := s))).mp s23a).2)
    exact hI
  -- 26. obtain e from line 25
  obtain ⟨e, ⟨s26a, s26b⟩⟩ := s25
  -- 27. inequalities
  have s27 : c < c + d / 2 := by linarith only [s20]
  -- 28. inequalities
  have s28 : c + d / 2 < c + d := by linarith only [s20]
  -- 29. proof
  have s29 : ∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), ((s < x ∧ x ≤ c + d / 2) ∧ y ≤ c + d / 2) ∧ abs (x - y) < d / 2 → abs (f x - f y) < ε := by
    intro x hK6
    intro y hK7
    intro hK8
    -- 29.1. transitivity, from K8, 23
    have s29_1 : c - d / 2 < x := by exact lt_trans s23b hK8.1.1.1
    -- 29.2. mun:abs-difference-lt c := y, δ := d/2, from K8
    have s29_2 : y - d / 2 < x ∧ x < y + d / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := y) (δ := d / 2))).mp hK8.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := y) (δ := d / 2))).mp hK8.2).2⟩
    -- 29.3. transitivity, from 29.1, 29.2
    have s29_3 : c - d / 2 < y + d / 2 := by exact lt_trans s29_1 s29_2.2
    -- 29.4. inequalities
    have s29_4 : c - d < y := by linarith only [s29_3]
    -- 29.5. transitivity, from 28, K8
    have s29_5 : y < c + d := by exact lt_of_le_of_lt hK8.1.2 s28
    -- 29.6. mun:abs-difference-lt x := y, δ := d, from 29.4, 29.5
    have s29_6 : abs (y - c) < d := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := y) (c := c) (δ := d))).mpr ⟨s29_4, s29_5⟩
    -- 29.7. inequalities
    have s29_7 : c - d < c - d / 2 := by linarith only [s28]
    -- 29.8. transitivity, from 29.1, 29.7
    have s29_8 : c - d < x := by exact lt_trans s29_7 s29_1
    -- 29.9. transitivity, from 28, K8
    have s29_9 : x < c + d := by exact lt_of_le_of_lt hK8.1.1.2 s28
    -- 29.10. mun:abs-difference-lt δ := d, from 29.8, 29.9
    have s29_10 : abs (x - c) < d := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := d))).mpr ⟨s29_8, s29_9⟩
    -- 29.11. instantiate x := x in line 19, from K6, 29.10
    have s29_11 : abs (f x - f c) < ε / 2 := by exact (s19b x hK6 s29_10)
    -- 29.12. instantiate x := y in line 19, from K7, 29.6
    have s29_12 : abs (f y - f c) < ε / 2 := by exact (s19b y hK7 s29_6)
    -- 29.13. thm:near-one-number p := f(x), q := f(y), r := f(c), from 29.11, 29.12
    exact (Parley.Stdlib.Continuity.NearOneNumber.near_one_number (p := f x) (q := f y) (r := f c) (ε := ε) s29_11 s29_12)
  set! m : ℝ := min e (d / 2) with hD4
  -- 30. mun:lt-min z := 0, x := e, y := d/2, from D4, 20, 26
  have s30 : m > 0 := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := e) (y := d / 2))).mpr ⟨s26a, s20⟩
  -- 31. proof
  have s31 : ∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ c + d / 2 ∧ y ≤ c + d / 2) ∧ abs (x - y) < m → abs (f x - f y) < ε := by
    intro x hK9
    intro y hK10
    intro hK11
    -- 31.1. mun:lt-min z := |x − y|, x := e, y := d/2, from D4, K11
    have s31_1 : abs (x - y) < e ∧ abs (x - y) < d / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - y)) (x := e) (y := d / 2))).mp hK11.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - y)) (x := e) (y := d / 2))).mp hK11.2).2⟩
    -- 31.2. axi:excluded-middle
    have s31_2 : x ≤ s ∨ ¬ x ≤ s := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x ≤ s))
    -- 31.3. axi:excluded-middle
    have s31_3 : y ≤ s ∨ ¬ y ≤ s := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := y ≤ s))
    -- 31.4. cases, from 31.2
    rcases s31_2 with hC1 | hC4
    · skip
      -- 31.4.1. cases, from 31.3
      rcases s31_3 with hC2 | hC3
      · skip
        -- 31.4.1.1. instantiate x := x, y := y in line 26, from C1, C2, K9, K10, 31.1
        exact (s26b x hK9 y hK10 ⟨⟨hC1, hC2⟩, s31_1.1⟩)
      · skip
        -- 31.4.1.2. inequalities, from C3
        have s31_4_1_2 : s < y := by linarith only [hC3]
        -- 31.4.1.3. mun:abs-difference-swap x := y, y := x
        have s31_4_1_3 : abs (y - x) = abs (x - y) := by exact (Parley.Stdlib.Numbers.AbsDifferenceSwap.abs_difference_swap (x := y) (y := x))
        -- 31.4.1.4. transitivity, from 31.1, 31.4.1.3
        have s31_4_1_4 : abs (y - x) < d / 2 := by exact Eq.trans_lt s31_4_1_3.symm.symm s31_1.2
        -- 31.4.1.5. instantiate x := y, y := x in line 29, from K9, K10, K11, 31.4.1.2, 31.4.1.4
        have s31_4_1_5 : abs (f y - f x) < ε := by exact (s29 y hK10 x hK9 ⟨⟨⟨s31_4_1_2, hK11.1.2⟩, hK11.1.1⟩, s31_4_1_4⟩)
        -- 31.4.1.6. mun:abs-difference-swap x := f(x), y := f(y)
        have s31_4_1_6 : abs (f x - f y) = abs (f y - f x) := by exact (Parley.Stdlib.Numbers.AbsDifferenceSwap.abs_difference_swap (x := f x) (y := f y))
        -- 31.4.1.7. transitivity, from 31.4.1.5, 31.4.1.6
        exact Eq.trans_lt s31_4_1_6.symm.symm s31_4_1_5
    · skip
      -- 31.4.2. inequalities, from C4
      have s31_4_2 : s < x := by linarith only [hC4]
      -- 31.4.3. instantiate x := x, y := y in line 29, from K9, K10, K11, 31.1, 31.4.2
      exact (s29 x hK9 y hK10 ⟨⟨⟨s31_4_2, hK11.1.1⟩, hK11.1.2⟩, s31_1.2⟩)
  -- 32. contradiction
  have s32 : b < c + d / 2 := by
    by_contra hS3
    -- 32.1. inequalities, from S3
    have s32_1 : c + d / 2 ≤ b := by linarith only [hS3]
    -- 32.2. transitivity, from 13, 27
    have s32_2 : a < c + d / 2 := by exact lt_of_le_of_lt s13 s27
    -- 32.3. inequalities
    have s32_3 : a ≤ c + d / 2 := by linarith only [s32_2]
    -- 32.4. def:interval x := c + d/2, from 32.1, 32.3
    have s32_4 : c + d / 2 ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := c + d / 2) (a := a) (b := b))).mpr ⟨⟨by trivial, s32_3⟩, s32_1⟩
    -- 32.5. exhibit, from 30, 31
    have s32_5 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ c + d / 2 ∧ y ≤ c + d / 2) ∧ abs (x - y) < δ → abs (f x - f y) < ε) := ⟨m, ⟨s30, s31⟩⟩
    -- 32.6. def:set-builder u := c + d/2, from D3, 32.4, 32.5
    have s32_6 : c + d / 2 ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), (x ≤ t ∧ y ≤ t) ∧ abs (x - y) < δ → abs (f x - f y) < ε))) (X := (Set.Icc a b : Set ℝ)) (u := c + d / 2))).mpr ⟨s32_4, s32_5⟩
    -- 32.7. instantiate s := c + d/2 in line 12, from 32.6
    have s32_7 : c + d / 2 ≤ c := by exact (s12 (c + d / 2) s32_6)
    -- 32.8. inequalities, from 27
    have s32_8 : ¬ c + d / 2 ≤ c := by linarith only [s27]
    exact s32_8 s32_7
  -- 33. proof
  have s33 : ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ c + d / 2 := by
    intro x hK12
    -- 33.1. def:interval, from K12
    have s33_1 : x ≤ b := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hK12).2
    -- 33.2. transitivity, from 32, 33.1
    have s33_2 : x < c + d / 2 := by exact lt_of_le_of_lt s33_1 s32
    -- 33.3. inequalities
    linarith only [s33_2]
  -- 34. proof
  have s34 : ∀ x ∈ (Set.Icc a b : Set ℝ), ∀ y ∈ (Set.Icc a b : Set ℝ), abs (x - y) < m → abs (f x - f y) < ε := by
    intro x hK13
    intro y hK14
    intro hK15
    -- 34.1. instantiate x := x in line 33, from K13
    have s34_1 : x ≤ c + d / 2 := by exact (s33 x hK13)
    -- 34.2. instantiate x := y in line 33, from K14
    have s34_2 : y ≤ c + d / 2 := by exact (s33 y hK14)
    -- 34.3. instantiate x := x, y := y in line 31, from K13, K14, K15, 34.1, 34.2
    exact (s31 x hK13 y hK14 ⟨⟨s34_1, s34_2⟩, hK15⟩)
  -- 35. exhibit, from 30, 34
  exact ⟨m, ⟨s30, s34⟩⟩

end Parley.Stdlib.Continuity.UniformlyContinuous
