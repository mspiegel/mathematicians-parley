module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousAtFromOn

theorem continuous_at_from_on (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (U : Set ℝ) (hH3 : U ⊆ D) (hH4 : U ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U)) (hH5 : U ⊆ D ∧ (∀ c ∈ U, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U, abs (x - c) < δ → abs (f x - f c) < ε)))) (c : ℝ) (hH6 : c ∈ U) :
    (c ∈ D ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε)))) := by
  -- 1. def:open, from H4
  have s1 : ∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U := hH4.2
  -- 2. instantiate x := c in line 1, from H6
  have s2 : ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ U := by exact (s1 c hH6)
  -- 3. obtain s from line 2
  obtain ⟨s, ⟨s3a, s3b⟩⟩ := s2
  -- 4. D2 D := U, from H5
  have s4 : ∀ c ∈ U, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U, abs (x - c) < δ → abs (f x - f c) < ε)) := hH5.2
  -- 5. mun:in-subset, from H3, H6
  have s5 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := U) (Y := D) (u := c) hH3 hH6)
  -- 6. mun:in-subset, from H1, 5
  -- 7. mun:function-domain, from H2
  have s7 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 8. substitute
  have s8 : c ∈ D := by
    have c1 : D = D := congrArg (fun t : Set ℝ => t) s7.symm
    have row1 : c ∈ D := Eq.subst (motive := (fun t : Set ℝ => c ∈ t)) c1 s5
    exact row1
  -- 9. proof
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε)) := by
    intro ε
    intro hK2
    -- 9.1. instantiate ε := ε in line 4, from K2
    have s9_1 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ U, abs (x - c) < δ → abs (f x - f c) < ε) := by exact ((s4 c hH6) ε hK2)
    -- 9.2. obtain p from line 9.1
    obtain ⟨p, ⟨s9_2a, s9_2b⟩⟩ := s9_1
    set m : ℝ := min p s with hD3
    -- 9.3. mun:lt-min z := 0, x := p, y := s, from D3, 3, 9.2
    have s9_3 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := s))).mpr ⟨s9_2a, s3a⟩
    -- 9.4. proof
    have s9_4 : ∀ t ∈ (Set.Ioo (c - m) (c + m) : Set ℝ) \ ({c} : Set ℝ), t ∈ D := by
      intro t hK3
      -- 9.4.1. mun:remove-member Y := (c − m, c + m), a := c, u := t, from K3
      have s9_4_1a : t ∈ (Set.Ioo (c - m) (c + m) : Set ℝ) := by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo (c - m) (c + m) : Set ℝ)) (a := c) (u := t))).mp hK3).1
      have s9_4_1b : t ≠ c := by
        have hI : t ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := (Set.Ioo (c - m) (c + m) : Set ℝ)) (a := c) (u := t))).mp hK3).2)
        exact hI
      -- 9.4.2. def:open-interval a := c − m, b := c + m, x := t, from 6, 9.4.1
      have s9_4_2 : c - m < t ∧ t < c + m := ⟨by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := t) (a := c - m) (b := c + m))).mp s9_4_1a).1.2, by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := t) (a := c - m) (b := c + m))).mp s9_4_1a).2⟩
      -- 9.4.3. mun:abs-difference-lt x := t, δ := m, from 6, 9.4.2
      have s9_4_3 : abs (t - c) < m := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := t) (c := c) (δ := m))).mpr ⟨s9_4_2.1, s9_4_2.2⟩
      -- 9.4.4. mun:lt-min z := |t − c|, x := p, y := s, from D3, 6, 9.4.3
      have s9_4_4a : abs (t - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (t - c)) (x := p) (y := s))).mp s9_4_3).1
      have s9_4_4b : abs (t - c) < s := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (t - c)) (x := p) (y := s))).mp s9_4_3).2
      -- 9.4.5. mun:abs-difference-lt x := t, δ := s, from 6, 9.4.4
      have s9_4_5 : c - s < t ∧ t < c + s := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := t) (c := c) (δ := s))).mp s9_4_4b).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := t) (c := c) (δ := s))).mp s9_4_4b).2⟩
      -- 9.4.6. def:open-interval a := c − s, b := c + s, x := t, from 6, 9.4.5
      have s9_4_6 : t ∈ (Set.Ioo (c - s) (c + s) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := t) (a := c - s) (b := c + s))).mpr ⟨⟨by trivial, s9_4_5.1⟩, s9_4_5.2⟩
      -- 9.4.7. mun:in-subset, from 3, 9.4.6
      have s9_4_7 : t ∈ U := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - s) (c + s) : Set ℝ)) (Y := U) (u := t) s3b s9_4_6)
      -- 9.4.8. mun:in-subset, from H3, 9.4.7
      have s9_4_8 : t ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := U) (Y := D) (u := t) hH3 s9_4_7)
      -- 9.4.9. substitute
      have c1 : D = D := congrArg (fun u : Set ℝ => u) s7.symm
      have row1 : t ∈ D := Eq.subst (motive := (fun u : Set ℝ => t ∈ u)) c1 s9_4_8
      exact row1
    -- 9.5. def:subset, from 9.4
    have s9_5 : (Set.Ioo (c - m) (c + m) : Set ℝ) \ ({c} : Set ℝ) ⊆ D := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (c - m) (c + m) : Set ℝ) \ ({c} : Set ℝ)) (Y := D))).mpr s9_4
    -- 9.6. proof
    have s9_6 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < m → abs (f x - f c) < ε := by
      intro x
      intro hK5
      -- 9.6.1. mun:lt-min z := |x − c|, x := p, y := s, from D3, K5, 6
      have s9_6_1a : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := s))).mp hK5.2).1
      have s9_6_1b : abs (x - c) < s := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := s))).mp hK5.2).2
      -- 9.6.2. mun:abs-difference-lt δ := s, from 6, 9.6.1
      have s9_6_2 : c - s < x ∧ x < c + s := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := s))).mp s9_6_1b).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := s))).mp s9_6_1b).2⟩
      -- 9.6.3. def:open-interval a := c − s, b := c + s, from 6, 9.6.2
      have s9_6_3 : x ∈ (Set.Ioo (c - s) (c + s) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := c - s) (b := c + s))).mpr ⟨⟨by trivial, s9_6_2.1⟩, s9_6_2.2⟩
      -- 9.6.4. mun:in-subset, from 3, 9.6.3
      have s9_6_4 : x ∈ U := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - s) (c + s) : Set ℝ)) (Y := U) (u := x) s3b s9_6_3)
      -- 9.6.5. instantiate x := x in line 9.2, from 9.6.1, 9.6.4
      exact (s9_2b x s9_6_4 s9_6_1a)
    -- 9.7. exhibit, from 9.3, 9.5, 9.6
    exact ⟨m, ⟨⟨s9_3, s9_5⟩, s9_6⟩⟩
  -- 10. def:limit a := c, L := f(c), from 9
  have s10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε)) := s9
  -- 11. D1, from 8, 10
  exact ⟨s8, s10⟩

end Parley.Stdlib.Continuity.ContinuousAtFromOn
