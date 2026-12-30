module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Parley.Items.Proofs.Wiedijk.FundamentalCalculus
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthExtended
public import Parley.Proofs.Wiedijk.FundamentalCalculus.LeftPart
public import Parley.Stdlib.Continuity.ExtremeValue
public import Parley.Stdlib.Continuity.ExtremeValueMinimum

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.HeightsHaveALeastBound

lemma heights_have_a_least_bound (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (x : ℝ) (hH6 : x ∈ (Set.Icc a b : Set ℝ)) :
    (∃ c : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u) → c ≤ u)) := by
  set! z : ℝ → ℝ := fun t : ℝ => (0 : ℝ) with hD4
  -- 1. obtain p: thm:extreme-value-minimum, from H3, H5
  obtain ⟨p, s1a, s1b⟩ := (Parley.Stdlib.Continuity.ExtremeValueMinimum.extreme_value_minimum (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5)
  -- 2. obtain q: thm:extreme-value, from H3, H5
  obtain ⟨q, s2a, s2b⟩ := (Parley.Stdlib.Continuity.ExtremeValue.extreme_value (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) hH5)
  -- 3. membership, from H4, 1
  -- 4. membership, from H4, 2
  -- 5. def:interval, from H6
  have s5 : (True ∧ a ≤ x) ∧ x ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hH6).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hH6).2⟩
  -- 6. def:interval x := a, from H3
  have r1295_1 : a ≤ a := by linarith
  have s6 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r1295_1⟩, hH3⟩
  -- 7. proof
  have s7 : ∀ t ∈ (Set.Icc a b : Set ℝ), True := by
    intro t hK1
    -- 7.1. D4, from K1
    have s7_1 : z t = 0 := by simp (disch := omega) only [hD4]
    -- 7.2. membership, from 7.1
    exact trivial
  -- 8. mun:function-into, from 7
  have s8 : Set.MapsTo z (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := z) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 9. D4, from 6
  have s9 : z a = 0 := by simp (disch := omega) only [hD4]
  -- 10. proof
  have s10 : ∀ u : ℝ, ∀ v : ℝ, ∀ N : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ a) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ N) → z v - z u ≤ (v - u) * N := by
    intro u
    intro v
    intro N
    intro hK5
    -- 10.1. restate K5
    have s10_1 : a ≤ u := by exact hK5.1.1.1
    -- 10.2. restate K5
    have s10_2 : u ≤ v := by exact hK5.1.1.2
    -- 10.3. restate K5
    have s10_3 : v ≤ a := by exact hK5.1.2
    -- 10.4. transitivity, from 10.2, 10.3
    have s10_4 : u ≤ a := by exact le_trans s10_2 s10_3
    -- 10.5. transitivity, from 10.1, 10.2
    have s10_5 : a ≤ v := by exact le_trans s10_1 s10_2
    -- 10.6. antisymmetry, from 10.1, 10.4
    have s10_6 : u = a := le_antisymm s10_4 s10_1
    -- 10.7. antisymmetry, from 10.3, 10.5
    have s10_7 : v = a := le_antisymm s10_3 s10_5
    -- 10.8. substitute u = a (line 10.6) into line 6
    have s10_8 : u ∈ (Set.Icc a b : Set ℝ) := Eq.subst (motive := (fun t : ℝ => t ∈ (Set.Icc a b : Set ℝ))) s10_6.symm s6
    -- 10.9. substitute v = a (line 10.7) into line 6
    have s10_9 : v ∈ (Set.Icc a b : Set ℝ) := Eq.subst (motive := (fun t : ℝ => t ∈ (Set.Icc a b : Set ℝ))) s10_7.symm s6
    -- 10.10. calculation
    have r1350_1 : a ∈ (Set.Icc a b : Set ℝ) := by exact s6
    have s10_10 : z a - z a = (a - a) * N := by
      calc z a - z a = 0 - 0 := congrArg (fun t : ℝ => t - t) s9
        _ = (a - a) * N := by
            refine (show 0 - 0 = (a - a) * N ↔ 0 = (a - a) * N by simp only [sub_zero]).mpr ?_
            ring1
    -- 10.11. substitute v = a (line 10.7) into line 10.10
    have r1356_1 : a ∈ (Set.Icc a b : Set ℝ) := by exact s6
    have r1356_2 : v ∈ (Set.Icc a b : Set ℝ) := by exact s10_9
    have s10_11 : z v - z a = (v - a) * N := Eq.subst (motive := (fun t : ℝ => z t - z a = (t - a) * N)) s10_7.symm s10_10
    -- 10.12. substitute u = a (line 10.6) into line 10.11
    have r1361_1 : u ∈ (Set.Icc a b : Set ℝ) := by exact s10_8
    have r1361_2 : v ∈ (Set.Icc a b : Set ℝ) := by exact s10_9
    have s10_12 : z v - z u = (v - u) * N := Eq.subst (motive := (fun t : ℝ => z v - z t = (v - t) * N)) s10_6.symm s10_11
    -- 10.13. inequalities
    have r1366_3 : u ∈ (Set.Icc a b : Set ℝ) := by exact s10_8
    have r1366_4 : v ∈ (Set.Icc a b : Set ℝ) := by exact s10_9
    linarith only [s10_12]
  -- 11. D1 h := z, x := a, from 9, 10
  have s11 : z a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ a) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → z v - z u ≤ (v - u) * M) := ⟨s9, s10⟩
  -- 12. proof
  have s12 : ∀ w ∈ (Set.Icc a x : Set ℝ), f p ≤ f w := by
    intro w hK6
    -- 12.1. lem:left-part, from H6, K6
    have s12_1 : w ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.LeftPart.left_part (a := a) (b := b) (x := x) hH6 (w := w) hK6)
    -- 12.2. instantiate w := w in line 1, from 12.1
    exact (s1b w s12_1)
  -- 13. obtain k: lem:growth-extended, from H3, H6, 3, 5, 6, 8, 11, 12
  obtain ⟨k, s13a, s13b⟩ := (Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthExtended.growth_extended (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) (h := z) (Set.mapsTo_univ _ _) (s := a) s6 (t := x) hH6 s5.1.2 s11 (m := f p) s12)
  -- 14. membership, from H6, 13
  -- 15. exhibit, from 13
  have s15 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = k x) := ⟨k, Set.mapsTo_univ _ _, ⟨s13b.1, rfl⟩⟩
  -- 16. D2 y := k(x), from 15
  have s16 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = k x) := s15
  -- 17. def:set-builder, from 14, 16
  have s17 : k x ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)} := by simpa only [Set.sep_univ, Set.mem_ofPred_eq] using ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y))) (X := (Set.univ : Set ℝ)) (u := k x))).mpr ⟨Set.mem_univ _, s16⟩
  -- 18. exhibit, from 17
  have s18 : ∃ v ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, True := ⟨k x, s17, trivial⟩
  -- 19. proof
  have s19 : ∀ y ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, y ≤ (x - a) * f q := by
    intro y hK7
    -- 19.1. def:set-builder, from K7
    have s19_1 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y) := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y))) (X := (Set.univ : Set ℝ)) (u := y))).mp (by simpa only [Set.mem_ofPred_eq, Set.sep_univ] using hK7)).2
    -- 19.2. D2, from 19.1
    have s19_2 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y) := s19_1
    -- 19.3. obtain h from line 19.2
    obtain ⟨h, s19_3a, s19_3b⟩ := s19_2
    -- 19.4. D1, from 19.3
    have s19_4 : h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ N : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ N) → h v - h u ≤ (v - u) * N) := ⟨s19_3b.1.1, s19_3b.1.2⟩
    -- 19.5. proof
    have s19_5 : ∀ w ∈ (Set.Icc a x : Set ℝ), f w ≤ f q := by
      intro w hK8
      -- 19.5.1. lem:left-part, from H6, K8
      have s19_5_1 : w ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.LeftPart.left_part (a := a) (b := b) (x := x) hH6 (w := w) hK8)
      -- 19.5.2. instantiate w := w in line 2, from 19.5.1
      exact (s2b w s19_5_1)
    -- 19.6. instantiate u := a, v := x, N := f(q) in line 19.4, from 4, 5, 19.5
    have r1432_1 : a ≤ a := by linarith
    have r1432_2 : x ≤ x := by linarith
    have s19_6 : h x - h a ≤ (x - a) * f q := by exact (s19_4.2 a x (f q) ⟨⟨⟨r1432_1, s5.1.2⟩, r1432_2⟩, s19_5⟩)
    -- 19.7. calculation
    calc y = h x := s19_3b.2.symm
      _ = h x - 0 := by
          refine (show h x = h x - 0 ↔ h x = h x by simp only [sub_zero]).mpr ?_
          ring1
      _ = h x - h a := congrArg (fun t : ℝ => h x - t) s19_4.1.symm
      _ ≤ (x - a) * f q := s19_6
  -- 20. membership, from 4
  -- 21. def:upper-bound, from 19
  have s21 : ∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ (x - a) * f q := s19
  -- 22. exhibit, from 20, 21
  have s22 : ∃ u : ℝ, ∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}, s ≤ u := ⟨(x - a) * f q, s21⟩
  -- 23. mun:set-builder-subset
  have s23 : {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)} ⊆ (Set.univ : Set ℝ) := by simpa only [Set.sep_univ, Set.mem_ofPred_eq] using (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun y : ℝ => ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y))) (X := (Set.univ : Set ℝ)))
  -- 24. axi:completeness, from 18, 22, 23
  exact (Parley.Items.Stdlib.Calculus.axi_completeness (S := {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h x = y)}) s23 s18 s22)

end Parley.Proofs.Wiedijk.FundamentalCalculus.HeightsHaveALeastBound
