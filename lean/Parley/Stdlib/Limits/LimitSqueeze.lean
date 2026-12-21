module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalMember
public import Parley.Stdlib.Limits.PuncturedIntervalShrinks

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitSqueeze

theorem limit_squeeze (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH4 : Set.MapsTo h D (Set.univ : Set ℝ)) (a : ℝ) (L : ℝ) (r : ℝ) (hH8 : r > 0) (hH9 : ∀ x ∈ D, 0 < abs (x - a) ∧ abs (x - a) < r → g x ≤ f x ∧ f x ≤ h x) (hH10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - L) < ε))) (hH11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (h x - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε)) := by
    intro ε
    intro hA1
    -- 1. def:limit f := g, from H10
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - L) < ε)) := hH10
    -- 2. def:limit f := h, from H11
    have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (h x - L) < ε)) := hH11
    -- 3. instantiate ε := ε in line 1, from A1
    have s3 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - L) < ε) := by exact (s1 ε hA1)
    -- 4. instantiate ε := ε in line 2, from A1
    have s4 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (h x - L) < ε) := by exact (s2 ε hA1)
    -- 5. obtain p from line 3
    obtain ⟨p, ⟨⟨s5a, s5b⟩, s5c⟩⟩ := s3
    -- 6. obtain q from line 4
    obtain ⟨q, ⟨⟨s6a, s6b⟩, s6c⟩⟩ := s4
    -- 7. substitute
    have s7 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ t)) c1 s5b
      exact row1
    -- 8. restate 5
    have s8 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < p → abs (g x - L) < ε := by exact s5c
    -- 9. restate 6
    have s9 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < q → abs (h x - L) < ε := by exact s6c
    set n : ℝ := min q r with hD2
    -- 10. mun:lt-min z := 0, x := q, y := r, from D2, H8, 6
    have s10 : 0 < n := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := q) (y := r))).mpr ⟨s6a, hH8⟩
    set m : ℝ := min p n with hD3
    -- 11. mun:lt-min z := 0, x := p, y := n, from D3, 5, 10
    have s11 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := n))).mpr ⟨s5a, s10⟩
    -- 12. mun:punctured-interval-shrinks q := n, from D3, 7
    have s12 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := by
      simp only [hD3] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Limits.PuncturedIntervalShrinks.punctured_interval_shrinks (D := D) (a := a) (p := p) (q := n) s7); push_cast at h; exact h)
    -- 13. substitute
    have s13 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ t)) c1 s12
      exact row1
    -- 14. proof
    have s14 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < m → abs (f x - L) < ε := by
      intro x
      intro hA2
      -- 14.1. mun:lt-min z := |x − a|, x := p, y := n, from A2, D3
      have s14_1a : abs (x - a) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := n))).mp hA2.2).1
      have s14_1b : abs (x - a) < n := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := n))).mp hA2.2).2
      -- 14.2. mun:lt-min z := |x − a|, x := q, y := r, from D2, 14.1
      have s14_2a : abs (x - a) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := q) (y := r))).mp s14_1b).1
      have s14_2b : abs (x - a) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := q) (y := r))).mp s14_1b).2
      -- 14.3. mun:punctured-interval-member δ := m, from A2
      have s14_3 : x ∈ (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := a) (δ := m) hA2)
      -- 14.4. mun:in-subset, from 12, 14.3
      have s14_4 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ)) (Y := D) (u := x) s12 s14_3)
      -- 14.5. instantiate x := x in H9, from A2, 14.2, 14.4
      have s14_5 : g x ≤ f x ∧ f x ≤ h x := by exact (hH9 x s14_4 ⟨hA2.1, s14_2b⟩)
      -- 14.6. instantiate x := x in line 8, from A2, 14.1
      have s14_6 : abs (g x - L) < ε := by exact (s8 x ⟨hA2.1, s14_1a⟩)
      -- 14.7. instantiate x := x in line 9, from A2, 14.2
      have s14_7 : abs (h x - L) < ε := by exact (s9 x ⟨hA2.1, s14_2a⟩)
      -- 14.8. mun:abs-difference-lt x := g(x), c := L, δ := ε, from 14.6
      have s14_8 : L - ε < g x ∧ g x < L + ε := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := g x) (c := L) (δ := ε))).mp s14_6).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := g x) (c := L) (δ := ε))).mp s14_6).2⟩
      -- 14.9. mun:abs-difference-lt x := h(x), c := L, δ := ε, from 14.7
      have s14_9 : L - ε < h x ∧ h x < L + ε := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := h x) (c := L) (δ := ε))).mp s14_7).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := h x) (c := L) (δ := ε))).mp s14_7).2⟩
      -- 14.10. transitivity, from 14.8, 14.5
      have s14_10 : L - ε < f x := by exact lt_of_lt_of_le s14_8.1 s14_5.1
      -- 14.11. transitivity, from 14.5, 14.9
      have s14_11 : f x < L + ε := by exact lt_of_le_of_lt s14_5.2 s14_9.2
      -- 14.12. join 14.10, 14.11
      have s14_12 : L - ε < f x ∧ f x < L + ε := ⟨s14_10, s14_11⟩
      -- 14.13. mun:abs-difference-lt x := f(x), c := L, δ := ε, from 14.12
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := L) (δ := ε))).mpr ⟨s14_12.1, s14_12.2⟩
    -- 15. exhibit, from 11, 13, 14
    exact ⟨m, ⟨⟨s11, s13⟩, s14⟩⟩
  -- the suffices line. def:limit, from G
  exact hG

end Parley.Stdlib.Limits.LimitSqueeze
