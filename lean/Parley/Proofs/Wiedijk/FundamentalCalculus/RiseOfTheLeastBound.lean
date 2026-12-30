module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Proofs.Wiedijk.FundamentalCalculus
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthExtended
public import Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthShortened

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.RiseOfTheLeastBound

lemma rise_of_the_least_bound (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (s : ℝ) (hH5 : s ∈ (Set.Icc a b : Set ℝ)) (t : ℝ) (hH6 : t ∈ (Set.Icc a b : Set ℝ)) (hH7 : s ≤ t) (m : ℝ) (M : ℝ) (hH10 : ∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w) (hH11 : ∀ w ∈ (Set.Icc s t : Set ℝ), f w ≤ M) (c : ℝ) (d : ℝ) (hH14 : (∀ d ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h s = y)}, d ≤ c) ∧ (∀ u : ℝ, (∀ c ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h s = y)}, c ≤ u) → c ≤ u)) (hH15 : (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y)}, s ≤ d) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y)}, s ≤ u) → d ≤ u)) :
    (t - s) * m ≤ d - c ∧ d - c ≤ (t - s) * M := by
  set! P : Set ℝ := {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h s = y)} with hD4
  set! Q : Set ℝ := {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y)} with hD5
  -- 1. def:least-upper-bound S := P, from D4, H14
  have s1a : ∀ s ∈ P, s ≤ c := hH14.1
  have s1b : ∀ u : ℝ, (∀ s ∈ P, s ≤ u) → c ≤ u := hH14.2
  -- 2. def:least-upper-bound S := Q, c := d, from D5, H15
  have s2a : ∀ s ∈ Q, s ≤ d := hH15.1
  have s2b : ∀ u : ℝ, (∀ s ∈ Q, s ≤ u) → d ≤ u := hH15.2
  -- 3. def:upper-bound S := P, from 1
  have s3 : ∀ y ∈ P, y ≤ c := s1a
  -- 4. def:upper-bound S := Q, from 2
  have s4 : ∀ y ∈ Q, y ≤ d := s2a
  -- 5. def:interval x := s, from H5
  have s5 : a ≤ s := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := s) (a := a) (b := b))).mp hH5).1.2
  -- 6. proof
  have s6 : ∀ y ∈ P, y ≤ d - (t - s) * m := by
    intro y hK1
    -- 6.1. def:set-builder, from D4, K1
    have s6_1 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h s = y) := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h s = y))) (X := (Set.univ : Set ℝ)) (u := y))).mp (by simpa only [hD4, Set.mem_ofPred_eq, Set.sep_univ] using hK1)).2
    -- 6.2. D2 x := s, from 6.1
    have s6_2 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h s = y) := s6_1
    -- 6.3. obtain h from line 6.2
    obtain ⟨h, s6_3a, s6_3b⟩ := s6_2
    -- 6.4. obtain k: lem:growth-extended, from H3, H5, H6, H7, H10, 6.3
    obtain ⟨k, s6_4a, s6_4b⟩ := (Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthExtended.growth_extended (a := a) (b := b) hH3 (f := f) (Set.mapsTo_univ _ _) (h := h) (Set.mapsTo_univ _ _) (s := s) hH5 (t := t) hH6 hH7 s6_3b.1 (m := m) hH10)
    -- 6.5. substitute h(s) = y (line 6.3) into line 6.4
    have s6_5 : k t = y + (t - s) * m := Eq.subst (motive := (fun u : ℝ => k t = u + (t - s) * m)) s6_3b.2 s6_4b.2
    -- 6.6. exhibit, from 6.4, 6.5
    have s6_6 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y + (t - s) * m) := ⟨k, Set.mapsTo_univ _ _, ⟨s6_4b.1, s6_5⟩⟩
    -- 6.7. D2 y := y + (t − s)·m, x := t, from 6.6
    have s6_7 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y + (t - s) * m) := s6_6
    -- 6.8. membership, from 6.1
    -- 6.9. def:set-builder, from D5, 6.7, 6.8
    have s6_9 : y + (t - s) * m ∈ Q := by simpa only [hD5, Set.sep_univ, Set.mem_ofPred_eq] using ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y))) (X := (Set.univ : Set ℝ)) (u := y + (t - s) * m))).mpr ⟨Set.mem_univ _, s6_7⟩
    -- 6.10. instantiate y := y + (t − s)·m in line 4, from 6.9
    have s6_10 : y + (t - s) * m ≤ d := by exact (s4 (y + (t - s) * m) s6_9)
    -- 6.11. inequalities
    linarith only [s6_10]
  -- 7. def:upper-bound S := P, from 6
  have s7 : ∀ a ∈ P, a ≤ d - (t - s) * m := s6
  -- 8. instantiate u := d − (t − s)·m in line 1, from 7
  have s8 : c ≤ d - (t - s) * m := by exact (s1b (d - (t - s) * m) s7)
  -- 9. inequalities
  have s9 : (t - s) * m ≤ d - c := by linarith only [s8]
  -- 10. proof
  have s10 : ∀ y ∈ Q, y ≤ c + (t - s) * M := by
    intro y hK2
    -- 10.1. def:set-builder, from D5, K2
    have s10_1 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y) := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y))) (X := (Set.univ : Set ℝ)) (u := y))).mp (by simpa only [hD5, Set.mem_ofPred_eq, Set.sep_univ] using hK2)).2
    -- 10.2. D2 x := t, from 10.1
    have s10_2 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h t = y) := s10_1
    -- 10.3. obtain h from line 10.2
    obtain ⟨h, s10_3a, s10_3b⟩ := s10_2
    -- 10.4. lem:growth-shortened, from H5, H6, H7, 10.3
    have s10_4 : h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M) := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthShortened.growth_shortened (a := a) (b := b) (f := f) (Set.mapsTo_univ _ _) (h := h) (Set.mapsTo_univ _ _) (s := s) hH5 (t := t) hH6 hH7 s10_3b.1)
    -- 10.5. membership, from H5, 10.3
    -- 10.6. exhibit, from 10.3, 10.4
    have s10_6 : ∃ g : ℝ → ℝ, Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((g a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → g v - g u ≤ (v - u) * M)) ∧ g s = h s) := ⟨h, Set.mapsTo_univ _ _, ⟨s10_4, rfl⟩⟩
    -- 10.7. D2 y := h(s), x := s, from 10.6
    have s10_7 : ∃ c : ℝ → ℝ, Set.MapsTo c (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((c a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → c v - c u ≤ (v - u) * M)) ∧ c s = h s) := s10_6
    -- 10.8. def:set-builder, from D4, 10.5, 10.7
    have s10_8 : h s ∈ P := by simpa only [hD4, Set.sep_univ, Set.mem_ofPred_eq] using ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun y : ℝ => ∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ h s = y))) (X := (Set.univ : Set ℝ)) (u := h s))).mpr ⟨Set.mem_univ _, s10_7⟩
    -- 10.9. instantiate y := h(s) in line 3, from 10.8
    have s10_9 : h s ≤ c := by exact (s3 (h s) s10_8)
    -- 10.10. D1 x := t, from 10.3
    have s10_10 : ∀ u : ℝ, ∀ v : ℝ, ∀ N : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ N) → h v - h u ≤ (v - u) * N := s10_3b.1.2
    -- 10.11. instantiate u := s, v := t, N := M in line 10.10, from H7, H11, 5
    have r1239_1 : t ≤ t := by linarith
    have s10_11 : h t - h s ≤ (t - s) * M := by exact (s10_10 s t M ⟨⟨⟨s5, hH7⟩, r1239_1⟩, hH11⟩)
    -- 10.12. substitute h(t) = y (line 10.3) into line 10.11
    have s10_12 : y - h s ≤ (t - s) * M := Eq.subst (motive := (fun u : ℝ => u - h s ≤ (t - s) * M)) s10_3b.2 s10_11
    -- 10.13. inequalities, from 10.9, 10.12
    linarith only [s10_9, s10_12]
  -- 11. def:upper-bound S := Q, from 10
  have s11 : ∀ a ∈ Q, a ≤ c + (t - s) * M := s10
  -- 12. instantiate u := c + (t − s)·M in line 2, from 11
  have s12 : d ≤ c + (t - s) * M := by exact (s2b (c + (t - s) * M) s11)
  -- 13. inequalities
  have s13 : d - c ≤ (t - s) * M := by linarith only [s12]
  -- 14. join 9, 13
  have s14a : (t - s) * m ≤ d - c := s9
  have s14b : d - c ≤ (t - s) * M := s13
  exact ⟨s14a, s14b⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.RiseOfTheLeastBound
