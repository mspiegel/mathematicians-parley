module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Field.Basic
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalInBoth
public import Parley.Stdlib.Limits.PuncturedIntervalMember

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitDifference

theorem limit_difference (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (a : ℝ) (L : ℝ) (M : ℝ) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - M) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs ((f - g) x - (L - M)) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs ((f - g) x - (L - M)) < ε)) := by
    intro ε
    intro hA1
    -- 1. inequalities
    have s1 : ε / 2 > 0 := by linarith only [hA1]
    -- 2. def:limit, from H8
    have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε)) := hH8
    -- 3. def:limit f := g, L := M, from H9
    have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - M) < ε)) := hH9
    -- 4. instantiate ε := ε/2 in line 2, from 1
    have s4 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε / 2) := by exact (s2 (ε / 2) s1)
    -- 5. instantiate ε := ε/2 in line 3, from 1
    have s5 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - M) < ε / 2) := by exact (s3 (ε / 2) s1)
    -- 6. obtain p from line 4
    obtain ⟨p, ⟨⟨s6a, s6b⟩, s6c⟩⟩ := s4
    -- 7. obtain q from line 5
    obtain ⟨q, ⟨⟨s7a, s7b⟩, s7c⟩⟩ := s5
    -- 8. substitute
    have s8 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) ⊆ t)) c1 s6b
      exact row1
    -- 9. substitute
    have s9 : (Set.Ioo (a - q) (a + q) : Set ℝ) \ ({a} : Set ℝ) ⊆ E := by
      have c1 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (a - q) (a + q) : Set ℝ) \ ({a} : Set ℝ) ⊆ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - q) (a + q) : Set ℝ) \ ({a} : Set ℝ) ⊆ t)) c1 s7b
      exact row1
    set m : ℝ := min p q with hD2
    -- 10. mun:lt-min z := 0, x := p, y := q, from D2, 6, 7
    have s10 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s6a, s7a⟩
    -- 11. mun:punctured-interval-in-both, from D2, 8, 9
    have s11 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := by
      simp only [hD2] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Limits.PuncturedIntervalInBoth.punctured_interval_in_both (D := D) (E := E) (a := a) (p := p) (q := q) s8 s9); push_cast at h; exact h)
    -- 12. substitute
    have s12 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ t ∩ E)) c1 s11
      have c2 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row2 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ t)) c2 row1
      have c3 : D ∩ E = D ∩ E := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_domain (X := D) (f := f) (Y := E) (g := g)).symm
      have row3 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ t)) c3 row2
      exact row3
    -- 13. restate 6
    have s13 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < p → abs (f x - L) < ε / 2 := by exact s6c
    -- 14. restate 7
    have s14 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < q → abs (g x - M) < ε / 2 := by exact s7c
    -- 15. proof
    have s15 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < m → abs ((f - g) x - (L - M)) < ε := by
      intro x
      intro hA2
      -- 15.1. mun:lt-min z := |x − a|, x := p, y := q, from A2, D2
      have s15_1a : abs (x - a) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := q))).mp hA2.2).1
      have s15_1b : abs (x - a) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := p) (y := q))).mp hA2.2).2
      -- 15.2. mun:punctured-interval-member δ := m, from A2
      have s15_2 : x ∈ (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := a) (δ := m) hA2)
      -- 15.3. mun:in-subset, from 11, 15.2
      have s15_3 : x ∈ D ∩ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ)) (Y := D ∩ E) (u := x) s11 s15_2)
      -- 15.4. def:intersection, from 15.3
      have s15_4a : x ∈ D := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := x))).mp s15_3).1
      have s15_4b : x ∈ E := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := x))).mp s15_3).2
      -- 15.5. instantiate x := x in line 13, from A2, 15.1
      have s15_5 : abs (f x - L) < ε / 2 := by exact (s13 x ⟨hA2.1, s15_1a⟩)
      -- 15.6. instantiate x := x in line 14, from A2, 15.1
      have s15_6 : abs (g x - M) < ε / 2 := by exact (s14 x ⟨hA2.1, s15_1b⟩)
      -- 15.7. mun:abs-difference-lt x := f(x), c := L, δ := ε/2, from 15.5
      have s15_7 : L - ε / 2 < f x ∧ f x < L + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := L) (δ := ε / 2))).mp s15_5).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := L) (δ := ε / 2))).mp s15_5).2⟩
      -- 15.8. mun:abs-difference-lt x := g(x), c := M, δ := ε/2, from 15.6
      have s15_8 : M - ε / 2 < g x ∧ g x < M + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := g x) (c := M) (δ := ε / 2))).mp s15_6).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := g x) (c := M) (δ := ε / 2))).mp s15_6).2⟩
      -- 15.9. inequalities
      have s15_9 : -M - ε / 2 < -g x := by linarith only [s15_8.2]
      -- 15.10. inequalities
      have s15_10 : -g x < -M + ε / 2 := by linarith only [s15_8.1]
      -- 15.11. inequalities, from 15.7, 15.9
      have s15_11 : L - M - ε < f x - g x := by linarith only [s15_7.1, s15_9]
      -- 15.12. inequalities, from 15.7, 15.10
      have s15_12 : f x - g x < L - M + ε := by linarith only [s15_7.2, s15_10]
      -- 15.13. join 15.11, 15.12
      have s15_13 : L - M - ε < f x - g x ∧ f x - g x < L - M + ε := ⟨s15_11, s15_12⟩
      -- 15.14. mun:abs-difference-lt x := f(x) − g(x), c := L − M, δ := ε, from 15.13
      have s15_14 : abs (f x - g x - (L - M)) < ε := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x - g x) (c := L - M) (δ := ε))).mpr ⟨s15_13.1, s15_13.2⟩
      -- 15.15. substitute
      have c1 : f x - g x = (f - g) x := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := D) (Y := E) (x := x) s15_4a s15_4b).symm
      have row1 : abs ((f - g) x - (L - M)) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - (L - M)) < ε)) c1 s15_14
      exact row1
    -- 16. exhibit, from 10, 12, 15
    exact ⟨m, ⟨⟨s10, s12⟩, s15⟩⟩
  -- the suffices line. def:limit f := f − g, L := L − M, from G
  exact hG

end Parley.Stdlib.Limits.LimitDifference
