module

public import Batteries.Tactic.Init
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ContinuousBounded
public import Parley.Stdlib.Continuity.ContinuousNumberMinus
public import Parley.Stdlib.Continuity.ContinuousReciprocal

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ExtremeValue

theorem extreme_value (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (∃ c ∈ (Set.Icc a b : Set ℝ), ∀ x ∈ (Set.Icc a b : Set ℝ), f x ≤ f c) := by
  set! T : Set ℝ := {y : ℝ | ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x} with hD3
  -- 1. mun:interval-real
  have s1 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 2. def:interval x := a, from H3
  have r2128_1 : a ≤ a := by linarith
  have s2 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r2128_1⟩, hH3⟩
  -- 3. obtain B: thm:continuous-bounded, from H3, H5
  obtain ⟨B, s3⟩ := (Parley.Stdlib.Continuity.ContinuousBounded.continuous_bounded (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5)
  -- 4. exhibit, from 2
  have s4 : ∃ x ∈ (Set.Icc a b : Set ℝ), f a = f x := ⟨a, s2, rfl⟩
  -- 5. def:set-builder u := f(a), from D3, 4
  have s5 : f a ∈ T := by
    have hI : f a ∈ {t : ℝ | ∃ x ∈ (Set.Icc a b : Set ℝ), t = f x} := by (have hyp := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x)) (X := (Set.univ : Set ℝ)) (u := f a))).mpr ⟨Set.mem_univ _, s4⟩); simp only [Set.mem_univ, true_and] at hyp; exact hyp)
    exact hI
  -- 6. mun:set-builder-subset, from D3
  have s6 : T ⊆ (Set.univ : Set ℝ) := by
    simp only [hD3] at ⊢
    push_cast at ⊢
    have hI : {t : ℝ | ∃ x ∈ (Set.Icc a b : Set ℝ), t = f x} ⊆ (Set.univ : Set ℝ) := by (have hyp := ((Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun y : ℝ => ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x)) (X := (Set.univ : Set ℝ)))); simp only [Set.mem_univ, true_and] at hyp; exact hyp)
    exact hI
  -- 7. proof
  have s7 : ∀ y ∈ T, y ≤ B := by
    intro y hK1
    -- 7.1. def:set-builder, from D3, K1
    have s7_1 : ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x := by
      have hI : ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x)) (X := (Set.univ : Set ℝ)) (u := y))).mp (by simpa only [hD3, Set.mem_ofPred_eq, Set.sep_univ] using hK1)).2)
      exact hI
    -- 7.2. obtain z from line 7.1
    obtain ⟨z, s7_2a, s7_2b⟩ := s7_1
    -- 7.3. instantiate x := z in line 3, from 7.2
    have s7_3 : f z ≤ B := by exact (s3 z s7_2a)
    -- 7.4. transitivity, from 7.2, 7.3
    exact Eq.trans_le s7_2b s7_3
  -- 8. def:upper-bound, from 7
  have s8 : ∀ s ∈ T, s ≤ B := s7
  -- 9. obtain M: axi:completeness, from 5, 6, 8
  obtain ⟨M, s9⟩ := (Parley.Items.Stdlib.Calculus.axi_completeness (S := T) s6 ⟨f a, s5, trivial⟩ ⟨B, s8⟩)
  -- 10. def:least-upper-bound, from 9
  have s10a : ∀ s ∈ T, s ≤ M := s9.1
  have s10b : ∀ u : ℝ, (∀ s ∈ T, s ≤ u) → M ≤ u := s9.2
  -- 11. def:upper-bound, from 10
  have s11 : ∀ y ∈ T, y ≤ M := s10a
  -- 12. proof
  have s12 : ∀ x ∈ (Set.Icc a b : Set ℝ), f x ≤ M := by
    intro x hK2
    -- 12.1. exhibit, from K2
    have s12_1 : ∃ z ∈ (Set.Icc a b : Set ℝ), f x = f z := ⟨x, hK2, rfl⟩
    -- 12.2. def:set-builder u := f(x), from D3, 12.1
    have s12_2 : f x ∈ T := by
      have hI : f x ∈ {t : ℝ | ∃ x ∈ (Set.Icc a b : Set ℝ), t = f x} := by (have hyp := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x)) (X := (Set.univ : Set ℝ)) (u := f x))).mpr ⟨Set.mem_univ _, s12_1⟩); simp only [Set.mem_univ, true_and] at hyp; exact hyp)
      exact hI
    -- 12.3. instantiate y := f(x) in line 11, from 12.2
    exact (s11 (f x) s12_2)
  -- 13. contradiction
  have s13 : ∃ c ∈ (Set.Icc a b : Set ℝ), f c = M := by
    by_contra hS1
    -- 13.1. proof
    have s13_1 : ∀ x ∈ (Set.Icc a b : Set ℝ), f x < M := by
      intro x hK3
      by_contra hS2
      -- 13.1.1. inequalities, from S2
      have s13_1_1 : M ≤ f x := by linarith only [hS2]
      -- 13.1.2. instantiate x := x in line 12, from K3
      have s13_1_2 : f x ≤ M := by exact (s12 x hK3)
      -- 13.1.3. antisymmetry, from 13.1.1, 13.1.2
      have s13_1_3 : f x = M := le_antisymm s13_1_2 s13_1_1
      -- 13.1.4. exhibit, from K3, 13.1.3
      have s13_1_4 : ∃ c ∈ (Set.Icc a b : Set ℝ), f c = M := ⟨x, hK3, s13_1_3⟩
      exact hS1 s13_1_4
    set! g : ℝ → ℝ := fun x : ℝ => M - f x with hD4
    -- 13.2. proof
    have s13_2 : ∀ x ∈ (Set.Icc a b : Set ℝ), g x = M - f x := by
      intro x hK4
      -- 13.2.1. D4, from K4
      simp (disch := omega) only [hD4]
    -- 13.3. membership, from D4
    have s13_3 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by intro x h_x; exact by trivial
    -- 13.4. mun:function-into, from 13.3
    have s13_4 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
    -- 13.5. thm:continuous-number-minus D := [a, b], k := M, from H5, 1, 13.2
    have r2231_1 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s13_4
    have s13_5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousNumberMinus.continuous_number_minus (D := (Set.Icc a b : Set ℝ)) s1 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) (k := M) hH5 s13_2)
    -- 13.6. proof
    have s13_6 : ∀ x ∈ (Set.Icc a b : Set ℝ), g x > 0 := by
      intro x hK5
      -- 13.6.1. instantiate x := x in line 13.1, from K5
      have s13_6_1 : f x < M := by exact (s13_1 x hK5)
      -- 13.6.2. inequalities
      have s13_6_2 : M - f x > 0 := by linarith only [s13_6_1]
      -- 13.6.3. D4, from K5
      have s13_6_3 : g x = M - f x := by simp (disch := omega) only [hD4]
      -- 13.6.4. substitute
      have c1 : M - f x = g x := congrArg (fun t : ℝ => t) s13_6_3.symm
      have row1 : g x > 0 := Eq.subst (motive := (fun t : ℝ => t > 0)) c1 s13_6_2
      exact row1
    -- 13.7. proof
    have s13_7 : ∀ x ∈ (Set.Icc a b : Set ℝ), g x ≠ 0 := by
      intro x hK6
      -- 13.7.1. instantiate x := x in line 13.6, from K6
      have s13_7_1 : g x > 0 := by exact (s13_6 x hK6)
      -- 13.7.2. inequalities
      exact ne_of_gt (by linarith only [s13_7_1])
    have r2270_1 : ∀ x ∈ (Set.Icc a b : Set ℝ), g x ≠ 0 := by exact s13_7
    set! h : ℝ → ℝ := fun x : ℝ => 1 / g x with hD5
    -- 13.8. proof
    have r2274_1 : ∀ x ∈ (Set.Icc a b : Set ℝ), g x ≠ 0 := by exact s13_7
    have s13_8 : ∀ x ∈ (Set.Icc a b : Set ℝ), h x = 1 / g x := by
      intro x hK7
      -- 13.8.1. instantiate x := x in line 13.7, from K7
      have s13_8_1 : g x ≠ 0 := by exact (s13_7 x hK7)
      -- 13.8.2. D5, from K7
      have r2282_1 : g x ≠ 0 := by exact s13_8_1
      simp (disch := omega) only [hD5]
    -- 13.9. membership, from D5
    have r2286_2 : ∀ x ∈ (Set.Icc a b : Set ℝ), g x ≠ 0 := by exact s13_7
    have s13_9 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by intro x h_x; exact by trivial
    -- 13.10. mun:function-into, from 13.9
    have s13_10 : Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := h) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
    -- 13.11. thm:continuous-reciprocal D := [a, b], from 1, 13.5, 13.7, 13.8
    have r2295_1 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s13_4
    have r2295_2 : Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s13_10
    have s13_11 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (h x - h c) < ε))) := by exact (Parley.Stdlib.Continuity.ContinuousReciprocal.continuous_reciprocal (D := (Set.Icc a b : Set ℝ)) s1 (g := g) (Set.mapsTo_univ _ _) (h := h) (Set.mapsTo_univ _ _) s13_5 s13_7 s13_8)
    -- 13.12. obtain K: thm:continuous-bounded f := h, from H3, 13.11
    have r2300_1 : Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s13_10
    obtain ⟨K, s13_12⟩ := (Parley.Stdlib.Continuity.ContinuousBounded.continuous_bounded (a := a) (b := b) hH3 (f := h) (Set.mapsTo_univ _ _) s13_11)
    -- 13.13. instantiate x := a in line 13.6, from 2
    have s13_13 : g a > 0 := by exact (s13_6 a s2)
    -- 13.14. inequalities
    have r2307_1 : a ∈ (Set.Icc a b : Set ℝ) := by exact s2
    have s13_14 : g a ≠ 0 := ne_of_gt (by linarith only [s13_13])
    -- 13.15. D5, from 2
    have r2314_1 : g a ≠ 0 := by exact s13_14
    have s13_15 : h a = 1 / g a := by simp (disch := omega) only [hD5]
    -- 13.16. mun:reciprocal-positive x := g(a), from 13.13
    have r2318_1 : a ∈ (Set.Icc a b : Set ℝ) := by exact s2
    have s13_16 : 1 / g a > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := g a) s13_13)
    -- 13.17. substitute
    have r2323_1 : a ∈ (Set.Icc a b : Set ℝ) := by exact s2
    have r2323_2 : g a ≠ 0 := by exact s13_14
    have s13_17 : h a > 0 := by
      have c1 : 1 / g a = h a := congrArg (fun t : ℝ => t) s13_15.symm
      have row1 : h a > 0 := Eq.subst (motive := (fun t : ℝ => t > 0)) c1 s13_16
      exact row1
    -- 13.18. instantiate x := a in line 13.12, from 2
    have s13_18 : h a ≤ K := by exact (s13_12 a s2)
    -- 13.19. transitivity, from 13.17, 13.18
    have s13_19 : 0 < K := by exact lt_of_lt_of_le s13_17 s13_18
    -- 13.20. inequalities
    have s13_20 : K ≠ 0 := ne_of_gt (by linarith only [s13_19])
    -- 13.21. mun:reciprocal-positive x := K, from 13.19
    have s13_21 : 1 / K > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := K) s13_19)
    -- 13.22. proof
    have r2346_1 : K ≠ 0 := by exact s13_20
    have s13_22 : ∀ x ∈ (Set.Icc a b : Set ℝ), f x ≤ M - 1 / K := by
      intro x hK8
      -- 13.22.1. instantiate x := x in line 13.6, from K8
      have s13_22_1 : g x > 0 := by exact (s13_6 x hK8)
      -- 13.22.2. instantiate x := x in line 13.7, from K8
      have s13_22_2 : g x ≠ 0 := by exact (s13_7 x hK8)
      -- 13.22.3. instantiate x := x in line 13.12, from K8
      have s13_22_3 : h x ≤ K := by exact (s13_12 x hK8)
      -- 13.22.4. D5, from K8
      have r2360_1 : g x ≠ 0 := by exact s13_22_2
      have s13_22_4 : h x = 1 / g x := by simp (disch := omega) only [hD5]
      -- 13.22.5. substitute
      have r2364_1 : g x ≠ 0 := by exact s13_22_2
      have s13_22_5 : 1 / g x ≤ K := by
        have c1 : h x = 1 / g x := congrArg (fun t : ℝ => t) s13_22_4
        have row1 : 1 / g x ≤ K := Eq.subst (motive := (fun t : ℝ => t ≤ K)) c1 s13_22_3
        exact row1
      -- 13.22.6. mun:multiply-le x := 1/g(x), y := K, c := g(x), from 13.22.1, 13.22.5
      have s13_22_6 : g x * (1 / g x) ≤ g x * K := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := 1 / g x) (y := K) (c := g x) s13_22_5 s13_22_1)
      -- 13.22.7. algebra, from 13.22.2
      have s13_22_7 : g x * (1 / g x) = 1 := by have hz1 : g x ≠ 0 := s13_22_2; field
      -- 13.22.8. substitute
      have r2378_1 : g x ≠ 0 := by exact s13_22_2
      have s13_22_8 : 1 ≤ g x * K := by
        have c1 : g x * (1 / g x) = 1 := congrArg (fun t : ℝ => t) s13_22_7
        have row1 : 1 ≤ g x * K := Eq.subst (motive := (fun t : ℝ => t ≤ g x * K)) c1 s13_22_6
        exact row1
      -- 13.22.9. mun:divide-le x := 1, y := g(x)·K, c := K, from 13.19, 13.22.8
      have s13_22_9 : 1 / K ≤ g x * K / K := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := (1 : ℝ)) (y := g x * K) (c := K) s13_22_8 s13_19)
      -- 13.22.10. algebra, from 13.20
      have s13_22_10 : g x * K / K = g x := by have hz1 : K ≠ 0 := s13_20; field
      -- 13.22.11. substitute
      have r2392_1 : K ≠ 0 := by exact s13_20
      have s13_22_11 : 1 / K ≤ g x := by
        have c1 : g x * K / K = g x := congrArg (fun t : ℝ => t) s13_22_10
        have row1 : 1 / K ≤ g x := Eq.subst (motive := (fun t : ℝ => 1 / K ≤ t)) c1 s13_22_9
        exact row1
      -- 13.22.12. D4, from K8
      have s13_22_12 : g x = M - f x := by simp (disch := omega) only [hD4]
      -- 13.22.13. substitute
      have r2401_1 : K ≠ 0 := by exact s13_20
      have s13_22_13 : 1 / K ≤ M - f x := by
        have c1 : g x = M - f x := congrArg (fun t : ℝ => t) s13_22_12
        have row1 : 1 / K ≤ M - f x := Eq.subst (motive := (fun t : ℝ => 1 / K ≤ t)) c1 s13_22_11
        exact row1
      -- 13.22.14. inequalities
      have r2407_2 : K ≠ 0 := by exact s13_20
      linarith only [s13_22_13]
    -- 13.23. proof
    have r2415_1 : K ≠ 0 := by exact s13_20
    have s13_23 : ∀ y ∈ T, y ≤ M - 1 / K := by
      intro y hK9
      -- 13.23.1. def:set-builder, from D3, K9
      have s13_23_1 : ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x := by
        have hI : ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ x ∈ (Set.Icc a b : Set ℝ), y = f x)) (X := (Set.univ : Set ℝ)) (u := y))).mp (by simpa only [hD3, Set.mem_ofPred_eq, Set.sep_univ] using hK9)).2)
        exact hI
      -- 13.23.2. obtain z from line 13.23.1
      obtain ⟨z, s13_23_2a, s13_23_2b⟩ := s13_23_1
      -- 13.23.3. instantiate x := z in line 13.22, from 13.23.2
      have r2426_1 : K ≠ 0 := by exact s13_20
      have s13_23_3 : f z ≤ M - 1 / K := by exact (s13_22 z s13_23_2a)
      -- 13.23.4. transitivity, from 13.23.2, 13.23.3
      have r2430_2 : K ≠ 0 := by exact s13_20
      exact Eq.trans_le s13_23_2b s13_23_3
    -- 13.24. def:upper-bound, from 13.23
    have r2435_1 : K ≠ 0 := by exact s13_20
    have s13_24 : ∀ s ∈ T, s ≤ M - 1 / K := s13_23
    -- 13.25. instantiate u := M − 1/K in line 10, from 13.24
    have r2439_1 : K ≠ 0 := by exact s13_20
    have s13_25 : M ≤ M - 1 / K := by exact (s10b (M - 1 / K) s13_24)
    -- 13.26. inequalities
    have r2443_1 : K ≠ 0 := by exact s13_20
    have s13_26 : M - 1 / K < M := by linarith only [s13_21]
    -- 13.27. inequalities, from 13.26
    have r2450_1 : K ≠ 0 := by exact s13_20
    have s13_27 : ¬ M ≤ M - 1 / K := by linarith only [s13_26]
    exact s13_27 s13_25
  -- 14. obtain c from line 13
  obtain ⟨c, s14a, s14b⟩ := s13
  -- 15. proof
  have s15 : ∀ x ∈ (Set.Icc a b : Set ℝ), f x ≤ f c := by
    intro x hK10
    -- 15.1. instantiate x := x in line 12, from K10
    have s15_1 : f x ≤ M := by exact (s12 x hK10)
    -- 15.2. substitute
    have c1 : M = f c := congrArg (fun t : ℝ => t) s14b.symm
    have row1 : f x ≤ f c := Eq.subst (motive := (fun t : ℝ => f x ≤ t)) c1 s15_1
    exact row1
  -- 16. exhibit, from 14, 15
  exact ⟨c, s14a, s15⟩

end Parley.Stdlib.Continuity.ExtremeValue
