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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalMember
public import Parley.Stdlib.Limits.PuncturedIntervalShrinks

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitLocal

theorem limit_local (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (a : ℝ) (L : ℝ) (r : ℝ) (hH8 : r > 0) (hH9 : (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) ⊆ D ∩ E) (hH10 : ∀ x ∈ (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ), f x = g x) (hH11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (g x - L) < ε)) := by
    intro ε
    intro hA1
    -- 1. def:limit, from H11
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε)) := hH11
    -- 2. instantiate ε := ε in line 1, from A1
    have s2 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε) := by exact (s1 ε hA1)
    -- 3. obtain p from line 2
    obtain ⟨p, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2
    -- 4. restate 3
    have s4 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < p → abs (f x - L) < ε := by exact s3c
    set m : ℝ := min r p with hD2
    -- 5. mun:lt-min z := 0, x := r, y := p, from D2, H8, 3
    have s5 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := r) (y := p))).mpr ⟨hH8, s3a⟩
    -- 6. mun:intersection-subset Y := E, Z := D
    have s6 : E ∩ D ⊆ E := by exact (Parley.Items.Stdlib.Sets.mun_intersection_subset (Y := E) (Z := D))
    -- 7. substitute
    have s7 : D ∩ E ⊆ E := by
      have c1 : E ∩ D = D ∩ E := by exact (Parley.Items.Stdlib.Sets.mun_intersection_commutes (Y := E) (Z := D))
      have row1 : D ∩ E ⊆ E := Eq.subst (motive := (fun t : Set ℝ => t ⊆ E)) c1 s6
      exact row1
    -- 8. mun:subset-transitive, from H9, 7
    have s8 : (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) ⊆ E := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ)) (Y := D ∩ E) (Z := E) hH9 s7)
    -- 9. mun:punctured-interval-shrinks D := E, p := r, q := p, from D2, 8
    have s9 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ E := by
      simp only [hD2] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Limits.PuncturedIntervalShrinks.punctured_interval_shrinks (D := E) (a := a) (p := r) (q := p) s8); push_cast at h; exact h)
    -- 10. substitute
    have s10 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ E := by
      have c1 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (a - m) (a + m) : Set ℝ) \ ({a} : Set ℝ) ⊆ t)) c1 s9
      exact row1
    -- 11. proof
    have s11 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < m → abs (g x - L) < ε := by
      intro x
      intro hA2
      -- 11.1. mun:lt-min z := |x − a|, x := r, y := p, from A2, D2
      have s11_1a : abs (x - a) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := r) (y := p))).mp hA2.2).1
      have s11_1b : abs (x - a) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - a)) (x := r) (y := p))).mp hA2.2).2
      -- 11.2. mun:punctured-interval-member δ := r, from A2, 11.1
      have s11_2 : x ∈ (Set.Ioo (a - r) (a + r) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x) (a := a) (δ := r) ⟨hA2.1, s11_1a⟩)
      -- 11.3. instantiate x := x in H10, from 11.2
      have s11_3 : f x = g x := by exact (hH10 x s11_2)
      -- 11.4. instantiate x := x in line 4, from A2, 11.1
      have s11_4 : abs (f x - L) < ε := by exact (s4 x ⟨hA2.1, s11_1b⟩)
      -- 11.5. substitute f(x) = g(x) (line 11.3) into line 11.4
      exact Eq.subst (motive := (fun t : ℝ => abs (t - L) < ε)) s11_3 s11_4
    -- 12. exhibit, from 5, 10, 11
    exact ⟨m, ⟨⟨s5, s10⟩, s11⟩⟩
  -- the suffices line. def:limit f := g, from G
  exact hG

end Parley.Stdlib.Limits.LimitLocal
