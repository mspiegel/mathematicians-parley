module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Proofs.Wiedijk.FundamentalCalculus
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthExtended

lemma growth_extended (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH5 : Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (s : ℝ) (hH6 : s ∈ (Set.Icc a b : Set ℝ)) (t : ℝ) (hH7 : t ∈ (Set.Icc a b : Set ℝ)) (hH8 : s ≤ t) (hH9 : h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) (m : ℝ) (hH11 : ∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w) :
    (∃ k : ℝ → ℝ, Set.MapsTo k (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((k a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → k v - k u ≤ (v - u) * M)) ∧ k t = h s + (t - s) * m)) := by
  set! k : ℝ → ℝ := fun x : ℝ => @ite _ (x ≤ s) (Classical.propDecidable (x ≤ s)) (h x) (h s + (x - s) * m) with hD4
  -- 1. D1 x := s, from H9
  have s1 : h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M) := ⟨hH9.1, hH9.2⟩
  -- 2. def:interval x := s, from H6
  have s2 : (True ∧ a ≤ s) ∧ s ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := s) (a := a) (b := b))).mp hH6).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := s) (a := a) (b := b))).mp hH6).2⟩
  -- 3. def:interval x := t, from H7
  have s3 : (True ∧ a ≤ t) ∧ t ≤ b := ⟨⟨by trivial, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := a) (b := b))).mp hH7).1.2⟩, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := t) (a := a) (b := b))).mp hH7).2⟩
  -- 4. def:interval x := a, from H3
  have r807_1 : a ≤ a := by linarith
  have s4 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r807_1⟩, hH3⟩
  -- 5. membership, from H5, H6
  -- 6. proof
  have s6 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by
    intro x hK1
    -- 6.1. axi:excluded-middle
    have s6_1 : x ≤ s ∨ ¬ x ≤ s := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x ≤ s))
    -- 6.2. cases, from 6.1
    -- what this block shows, Lean's types give
    exact trivial
  -- 7. mun:function-into, from 6
  have s7 : Set.MapsTo k (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := k) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 8. D4, from 2, 4
  have s8 : k a = h a := by simp (disch := omega) only [hD4, ↓ite_eq_left s2.1.2]
  -- 9. D4, from H6
  have r855_1 : s ≤ s := by linarith
  have s9 : k s = h s := by simp (disch := omega) only [hD4, ↓ite_eq_left r855_1]
  -- 10. proof
  have s10 : ∀ x ∈ (Set.Icc a b : Set ℝ), s ≤ x → k x = h s + (x - s) * m := by
    intro x hK2
    intro hK3
    -- 10.1. mun:le-cases x := s, y := x, from K3
    have s10_1 : s < x ∨ s = x := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := s) (y := x))).mp hK3
    -- 10.2. cases, from 10.1
    rcases s10_1 with hC3 | hC4
    · skip
      -- 10.2.1. inequalities, from C3
      have s10_2_1 : ¬ x ≤ s := by linarith only [hC3]
      -- 10.2.2. D4, from K2, 10.2.1
      simp (disch := omega) only [hD4, ↓ite_eq_right s10_2_1]
    · skip
      -- 10.2.3. substitute s = x (C4) into line 9
      have s10_2_3 : k x = h s := Eq.subst (motive := (fun u : ℝ => k u = h s)) hC4 s9
      -- 10.2.4. algebra, from C4
      have s10_2_4 : h s = h s + (x - s) * m := by linear_combination (m) * hC4
      -- 10.2.5. transitivity, from 10.2.3, 10.2.4
      exact Eq.trans s10_2_3 s10_2_4
  -- 11. proof
  have s11 : ∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → k v - k u ≤ (v - u) * M := by
    intro u
    intro v
    intro M
    intro hK7
    -- 11.1. transitivity, from 3, K7
    have s11_1 : v ≤ b := by exact le_trans hK7.1.2 s3.2
    -- 11.2. calculation
    have s11_2 : a ≤ v := by
      calc a ≤ u := hK7.1.1.1
        _ ≤ v := hK7.1.1.2
    -- 11.3. def:interval x := v, from 11.1, 11.2
    have s11_3 : v ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := v) (a := a) (b := b))).mpr ⟨⟨by trivial, s11_2⟩, s11_1⟩
    -- 11.4. transitivity, from K7, 11.1
    have s11_4 : u ≤ b := by exact le_trans hK7.1.1.2 s11_1
    -- 11.5. def:interval x := u, from K7, 11.4
    have s11_5 : u ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := a) (b := b))).mpr ⟨⟨by trivial, hK7.1.1.1⟩, s11_4⟩
    -- 11.6. axi:excluded-middle
    have s11_6 : v ≤ s ∨ ¬ v ≤ s := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := v ≤ s))
    -- 11.7. axi:excluded-middle
    have s11_7 : u ≤ s ∨ ¬ u ≤ s := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := u ≤ s))
    -- 11.8. cases, from 11.6
    rcases s11_6 with hC5 | hC6
    · skip
      -- 11.8.1. transitivity, from C5, K7
      have s11_8_1 : u ≤ s := by exact le_trans hK7.1.1.2 hC5
      -- 11.8.2. instantiate u := u, v := v, M := M in line 1, from C5, K7
      have s11_8_2 : h v - h u ≤ (v - u) * M := by exact (s1.2 u v M ⟨⟨⟨hK7.1.1.1, hK7.1.1.2⟩, hC5⟩, hK7.2⟩)
      -- 11.8.3. D4, from 11.5, 11.8.1
      have s11_8_3 : k u = h u := by simp (disch := omega) only [hD4, ↓ite_eq_left s11_8_1]
      -- 11.8.4. D4, from C5, 11.3
      have s11_8_4 : k v = h v := by simp (disch := omega) only [hD4, ↓ite_eq_left hC5]
      -- 11.8.5. calculation
      have r940_1 : u ∈ (Set.Icc a b : Set ℝ) := by exact s11_5
      have r940_2 : v ∈ (Set.Icc a b : Set ℝ) := by exact s11_3
      calc k v - k u = h v - k u := congrArg (fun w : ℝ => w - k u) s11_8_4
        _ = h v - h u := congrArg (fun w : ℝ => h v - w) s11_8_3
        _ ≤ (v - u) * M := s11_8_2
    · skip
      -- 11.8.6. inequalities, from C6
      have s11_8_6 : s < v := by linarith only [hC6]
      -- 11.8.7. inequalities
      have s11_8_7 : s ≤ v := by linarith only [s11_8_6]
      -- 11.8.8. def:interval a := s, b := t, x := v, from K7, 11.8.7
      have s11_8_8 : v ∈ (Set.Icc s t : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := v) (a := s) (b := t))).mpr ⟨⟨by trivial, s11_8_7⟩, hK7.1.2⟩
      -- 11.8.9. def:interval a := u, b := v, x := v, from K7
      have r962_1 : v ≤ v := by linarith
      have s11_8_9 : v ∈ (Set.Icc u v : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := v) (a := u) (b := v))).mpr ⟨⟨by trivial, hK7.1.1.2⟩, r962_1⟩
      -- 11.8.10. instantiate w := v in H11, from 11.8.8
      have s11_8_10 : m ≤ f v := by exact (hH11 v s11_8_8)
      -- 11.8.11. instantiate w := v in K7, from 11.8.9
      have s11_8_11 : f v ≤ M := by exact (hK7.2 v s11_8_9)
      -- 11.8.12. transitivity, from 11.8.10, 11.8.11
      have s11_8_12 : m ≤ M := by exact le_trans s11_8_10 s11_8_11
      -- 11.8.13. instantiate x := v in line 10, from 11.3, 11.8.7
      have s11_8_13 : k v = h s + (v - s) * m := by exact (s10 v s11_3 s11_8_7)
      -- 11.8.14. cases, from 11.7
      rcases s11_7 with hC7 | hC8
      · skip
        -- 11.8.14.1. D4, from C7, 11.5
        have s11_8_14_1 : k u = h u := by simp (disch := omega) only [hD4, ↓ite_eq_left hC7]
        -- 11.8.14.2. proof
        have s11_8_14_2 : ∀ w ∈ (Set.Icc u s : Set ℝ), f w ≤ M := by
          intro w hK8
          -- 11.8.14.2.1. def:interval a := u, b := s, x := w, from K8
          have s11_8_14_2_1 : u ≤ w ∧ w ≤ s := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := w) (a := u) (b := s))).mp hK8).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := w) (a := u) (b := s))).mp hK8).2⟩
          -- 11.8.14.2.2. transitivity, from 11.8.7, 11.8.14.2.1
          have s11_8_14_2_2 : w ≤ v := by exact le_trans s11_8_14_2_1.2 s11_8_7
          -- 11.8.14.2.3. def:interval a := u, b := v, x := w, from 11.8.14.2.1, 11.8.14.2.2
          have s11_8_14_2_3 : w ∈ (Set.Icc u v : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := w) (a := u) (b := v))).mpr ⟨⟨by trivial, s11_8_14_2_1.1⟩, s11_8_14_2_2⟩
          -- 11.8.14.2.4. instantiate w := w in K7, from 11.8.14.2.3
          exact (hK7.2 w s11_8_14_2_3)
        -- 11.8.14.3. instantiate u := u, v := s, M := M in line 1, from C7, K7, 11.8.14.2
        have r1004_1 : s ≤ s := by linarith
        have s11_8_14_3 : h s - h u ≤ (s - u) * M := by exact (s1.2 u s M ⟨⟨⟨hK7.1.1.1, hC7⟩, r1004_1⟩, s11_8_14_2⟩)
        -- 11.8.14.4. inequalities
        have s11_8_14_4 : v - s > 0 := by linarith only [s11_8_6]
        -- 11.8.14.5. mun:multiply-le x := m, y := M, c := v − s, from 11.8.12
        have r1014_1 : v - s > 0 := by exact s11_8_14_4
        have s11_8_14_5 : (v - s) * m ≤ (v - s) * M := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := m) (y := M) (c := v - s) s11_8_12 r1014_1)
        -- 11.8.14.6. inequalities, from 11.8.14.3, 11.8.14.5
        have s11_8_14_6 : h s - h u + (v - s) * m ≤ (s - u) * M + (v - s) * M := by linarith only [s11_8_14_3, s11_8_14_5]
        -- 11.8.14.7. calculation
        have r1023_3 : u ∈ (Set.Icc a b : Set ℝ) := by exact s11_5
        have r1023_4 : v ∈ (Set.Icc a b : Set ℝ) := by exact s11_3
        calc k v - k u = h s + (v - s) * m - k u := congrArg (fun w : ℝ => w - k u) s11_8_13
          _ = h s + (v - s) * m - h u := congrArg (fun w : ℝ => h s + (v - s) * m - w) s11_8_14_1
          _ = h s - h u + (v - s) * m := by ring1
          _ ≤ (s - u) * M + (v - s) * M := s11_8_14_6
          _ = (v - u) * M := by ring1
      · skip
        -- 11.8.14.8. inequalities, from C8
        have s11_8_14_8 : s < u := by linarith only [hC8]
        -- 11.8.14.9. inequalities
        have s11_8_14_9 : s ≤ u := by linarith only [s11_8_14_8]
        -- 11.8.14.10. instantiate x := u in line 10, from 11.5, 11.8.14.9
        have s11_8_14_10 : k u = h s + (u - s) * m := by exact (s10 u s11_5 s11_8_14_9)
        -- 11.8.14.11. inequalities
        have s11_8_14_11 : 0 ≤ v - u := by linarith only [hK7.1.1.2]
        -- 11.8.14.12. mun:multiply-le-nonneg x := m, y := M, c := v − u, from 11.8.12, 11.8.14.11
        have s11_8_14_12 : m * (v - u) ≤ M * (v - u) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := m) (y := M) (c := v - u) s11_8_12 s11_8_14_11)
        -- 11.8.14.13. calculation
        have r1057_2 : u ∈ (Set.Icc a b : Set ℝ) := by exact s11_5
        have r1057_3 : v ∈ (Set.Icc a b : Set ℝ) := by exact s11_3
        calc k v - k u = h s + (v - s) * m - k u := congrArg (fun w : ℝ => w - k u) s11_8_13
          _ = h s + (v - s) * m - (h s + (u - s) * m) := congrArg (fun w : ℝ => h s + (v - s) * m - w) s11_8_14_10
          _ = m * (v - u) := by ring1
          _ ≤ M * (v - u) := s11_8_14_12
          _ = (v - u) * M := by ring1
  -- 12. transitivity, from 1, 8
  have r1068_1 : a ∈ (Set.Icc a b : Set ℝ) := by exact s4
  have s12 : k a = 0 := by exact (Eq.trans s1.1.symm s8.symm).symm
  -- 13. D1 h := k, x := t, from 11, 12
  have s13 : k a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → k v - k u ≤ (v - u) * M) := ⟨s12, s11⟩
  -- 14. instantiate x := t in line 10, from H7, H8
  have s14 : k t = h s + (t - s) * m := by exact (s10 t hH7 hH8)
  -- 15. exhibit, from 7, 13, 14
  exact ⟨k, Set.mapsTo_univ _ _, ⟨s13, s14⟩⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthExtended
