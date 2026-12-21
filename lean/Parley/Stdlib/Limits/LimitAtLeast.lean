module

public import Batteries.Tactic.Init
public import Mathlib.Algebra.Group.DivInvMonoid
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalMember
public import Parley.Stdlib.Limits.PuncturedIntervalPoint

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitAtLeast

theorem limit_at_least (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (a : ℝ) (L : ℝ) (B : ℝ) (r : ℝ) (hH7 : r > 0) (hH8 : ∀ x ∈ D, 0 < abs (x - a) ∧ abs (x - a) < r → B ≤ f x) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) :
    B ≤ L := by
  -- the theorem. contradiction
  by_contra hS
  -- 1. inequalities, from S
  have s1 : L < B := by linarith only [hS]
  -- 2. inequalities
  have s2 : B - L > 0 := by linarith only [s1]
  -- 3. def:limit, from H9
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε)) := hH9
  -- 4. instantiate ε := B − L in line 3, from 2
  have s4 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < B - L) := by exact (s3 (B - L) s2)
  -- 5. obtain p from line 4
  obtain ⟨p, ⟨⟨s5a, s5b⟩, s5c⟩⟩ := s4
  set m : ℝ := min p r with hD2
  -- 6. mun:lt-min z := 0, x := p, y := r, from D2, H7, 5
  have s6 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := r))).mpr ⟨s5a, hH7⟩
  set x₁ : ℝ := a + m / 2 with hD3
  -- 7. mun:punctured-interval-point, from D3, 6
  have s7 : 0 < abs (x₁ - a) ∧ abs (x₁ - a) < m := ⟨by
    simp only [hD3] at ⊢
    exact ((Parley.Stdlib.Limits.PuncturedIntervalPoint.punctured_interval_point (a := a) (m := m) s6)).1, by
    simp only [hD3] at ⊢
    exact ((Parley.Stdlib.Limits.PuncturedIntervalPoint.punctured_interval_point (a := a) (m := m) s6)).2⟩
  -- 8. mun:lt-min z := |x₁ − a|, x := p, y := r, from D2, 7
  have s8a : abs (x₁ - a) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - a)) (x := p) (y := r))).mp s7.2).1
  have s8b : abs (x₁ - a) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - a)) (x := p) (y := r))).mp s7.2).2
  -- 9. mun:punctured-interval-member x := x₁, δ := p, from 7, 8
  have s9 : x₁ ∈ (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x₁) (a := a) (δ := p) ⟨s7.1, s8a⟩)
  -- 10. mun:in-subset, from 5, 9
  have s10 : x₁ ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ)) (Y := D) (u := x₁) s5b s9)
  -- 11. substitute
  have s11 : x₁ ∈ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
    have row1 : x₁ ∈ D := Eq.subst (motive := (fun t : Set ℝ => x₁ ∈ t)) c1 s10
    exact row1
  -- 12. restate 5
  have s12 : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < p → abs (f x - L) < B - L := by exact s5c
  -- 13. instantiate x := x₁ in line 12, from 7, 8
  have s13 : abs (f x₁ - L) < B - L := by exact (s12 x₁ ⟨s7.1, s8a⟩)
  -- 14. instantiate x := x₁ in H8, from 7, 8, 11
  have s14 : B ≤ f x₁ := by exact (hH8 x₁ s11 ⟨s7.1, s8b⟩)
  -- 15. mun:abs-difference-lt x := f(x₁), c := L, δ := B − L, from 13
  have s15 : L - (B - L) < f x₁ ∧ f x₁ < L + (B - L) := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x₁) (c := L) (δ := B - L))).mp s13).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x₁) (c := L) (δ := B - L))).mp s13).2⟩
  -- 16. restate 15
  have s16 : f x₁ < L + (B - L) := by exact s15.2
  -- 17. substitute
  have s17 : f x₁ < B := by
    have c1 : L + (B - L) = B := by ring1
    have row1 : f x₁ < B := Eq.subst (motive := (fun t : ℝ => f x₁ < t)) c1 s16
    exact row1
  -- 18. inequalities, from 17
  have s18 : ¬ B ≤ f x₁ := by linarith only [s17]
  exact s18 s14

end Parley.Stdlib.Limits.LimitAtLeast
