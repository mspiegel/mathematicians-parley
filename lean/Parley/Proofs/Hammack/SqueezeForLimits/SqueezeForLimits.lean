module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/hammack/squeeze-for-limits.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SqueezeForLimits.SqueezeForLimits

theorem squeeze_for_limits (f : ℝ → ℝ) (g : ℝ → ℝ) (h : ℝ → ℝ) (c : ℝ) (L : ℝ) (hH6 : ∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → g x ≤ f x ∧ f x ≤ h x)) (hH7 : Filter.Tendsto g (nhdsWithin c ((Set.univ : Set ℝ) \ {c})) (nhds L)) (hH8 : Filter.Tendsto h (nhdsWithin c ((Set.univ : Set ℝ) \ {c})) (nhds L)) :
    Filter.Tendsto f (nhdsWithin c ((Set.univ : Set ℝ) \ {c})) (nhds L) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (f x - L) < ε)) := by
    intro ε
    intro hA1
    -- 1. def:limit-at D := ℝ, f := g, from H7
    have r31_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (g x - L) < ε)) := by
      have hI : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (g x - L) < ε)) := by (have h := (((Parley.Items.Stdlib.Calculus.def_limit_at (f := g) (D := (Set.univ : Set ℝ)) r31_1 (c := c) (L := L))).mp hH7); simp only [Set.mem_univ, true_implies] at h; exact h)
      exact hI
    -- 2. def:limit-at D := ℝ, f := h, from H8
    have r35_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
    have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (h x - L) < ε)) := by
      have hI : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (h x - L) < ε)) := by (have h := (((Parley.Items.Stdlib.Calculus.def_limit_at (f := h) (D := (Set.univ : Set ℝ)) r35_1 (c := c) (L := L))).mp hH8); simp only [Set.mem_univ, true_implies] at h; exact h)
      exact hI
    -- 3. instantiate ε := ε in line 1, from A1
    have s3 : ∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (g x - L) < ε) := by exact (s1 ε hA1)
    -- 4. instantiate ε := ε in line 2, from A1
    have s4 : ∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (h x - L) < ε) := by exact (s2 ε hA1)
    -- 5. obtain p from H6
    obtain ⟨p, ⟨s5a, s5b⟩⟩ := hH6
    -- 6. obtain q from line 3
    obtain ⟨q, ⟨s6a, s6b⟩⟩ := s3
    -- 7. obtain r from line 4
    obtain ⟨r, ⟨s7a, s7b⟩⟩ := s4
    set m : ℝ := min p q with hD1
    set n : ℝ := min m r with hD2
    -- 8. mun:lt-min z := 0, x := p, y := q, from 5, 6
    have s8 : 0 < min p q := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s5a, s6a⟩
    -- 9. inequalities, from D1, 8
    have s9 : 0 < m := by linarith only [s8, hD1]
    -- 10. mun:lt-min z := 0, x := m, y := r, from 7, 9
    have s10 : 0 < min m r := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := m) (y := r))).mpr ⟨s9, s7a⟩
    -- 11. inequalities, from D2, 10
    have s11 : n > 0 := by linarith only [s10, hD2]
    -- 12. proof
    have s12 : ∀ x : ℝ, x ≠ c ∧ abs (x - c) < n → abs (f x - L) < ε := by
      intro x
      intro hA2
      -- 12.1. mun:lt-min z := |x − c|, x := m, y := r, from A2, D2
      have s12_1 : abs (x - c) < m ∧ abs (x - c) < r := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := m) (y := r))).mp hA2.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := m) (y := r))).mp hA2.2).2⟩
      -- 12.2. mun:lt-min z := |x − c|, x := p, y := q, from D1, 12.1
      have s12_2 : abs (x - c) < p ∧ abs (x - c) < q := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp s12_1.1).1, by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp s12_1.1).2⟩
      -- 12.3. join A2, 12.2
      have s12_3 : x ≠ c ∧ abs (x - c) < p := ⟨hA2.1, s12_2.1⟩
      -- 12.4. join A2, 12.2
      have s12_4 : x ≠ c ∧ abs (x - c) < q := ⟨hA2.1, s12_2.2⟩
      -- 12.5. join A2, 12.1
      have s12_5 : x ≠ c ∧ abs (x - c) < r := ⟨hA2.1, s12_1.2⟩
      -- 12.6. instantiate x := x in line 5, from 12.3
      have s12_6 : g x ≤ f x ∧ f x ≤ h x := by exact (s5b x s12_3)
      -- 12.7. instantiate x := x in line 6, from 12.4
      have s12_7 : abs (g x - L) < ε := by exact (s6b x s12_4)
      -- 12.8. instantiate x := x in line 7, from 12.5
      have s12_8 : abs (h x - L) < ε := by exact (s7b x s12_5)
      -- 12.9. mun:abs-difference-lt x := g(x), c := L, δ := ε, from 12.7
      have s12_9 : L - ε < g x := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := g x) (c := L) (δ := ε))).mp s12_7).1
      -- 12.10. mun:abs-difference-lt x := h(x), c := L, δ := ε, from 12.8
      have s12_10 : h x < L + ε := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := h x) (c := L) (δ := ε))).mp s12_8).2
      -- 12.11. transitivity, from 12.9, 12.6
      have s12_11 : L - ε < f x := by exact lt_of_lt_of_le s12_9 s12_6.1
      -- 12.12. transitivity, from 12.6, 12.10
      have s12_12 : f x < L + ε := by exact lt_of_le_of_lt s12_6.2 s12_10
      -- 12.13. join 12.11, 12.12
      have s12_13 : L - ε < f x ∧ f x < L + ε := ⟨s12_11, s12_12⟩
      -- 12.14. mun:abs-difference-lt x := f(x), c := L, δ := ε, from 12.13
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := L) (δ := ε))).mpr ⟨s12_13.1, s12_13.2⟩
    -- 13. exhibit, from 11, 12
    exact ⟨n, ⟨s11, s12⟩⟩
  -- the suffices line. def:limit-at D := ℝ, from G
  have r23_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  exact ((Parley.Items.Stdlib.Calculus.def_limit_at (f := f) (D := (Set.univ : Set ℝ)) r23_1 (c := c) (L := L))).mpr (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using hG)

end Parley.Proofs.Hammack.SqueezeForLimits.SqueezeForLimits
