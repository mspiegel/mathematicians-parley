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
public import Mathlib.Order.Basic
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.PuncturedIntervalMember

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.LimitOrder

theorem limit_order (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (a : ℝ) (L : ℝ) (M : ℝ) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε))) (hH7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - M) < ε))) :
    M ≤ L := by
  -- the theorem. contradiction
  by_contra hS
  -- 1. inequalities, from S
  have s1 : L < M := by linarith only [hS]
  -- 2. inequalities
  have s2 : (M - L) / 3 > 0 := by linarith only [s1]
  -- 3. D1, from H6
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < ε)) := hH6
  -- 4. D1 L := M, from H7
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - M) < ε)) := hH7
  -- 5. instantiate ε := (M − L)/3 in line 3, from 2
  have s5 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - L) < (M - L) / 3) := by exact (s3 ((M - L) / 3) s2)
  -- 6. instantiate ε := (M − L)/3 in line 4, from 2
  have s6 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (a - δ) (a + δ) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < δ → abs (f x - M) < (M - L) / 3) := by exact (s4 ((M - L) / 3) s2)
  -- 7. obtain p from line 5
  obtain ⟨p, ⟨⟨s7a, s7b⟩, s7c⟩⟩ := s5
  -- 8. obtain q from line 6
  obtain ⟨q, ⟨⟨s8a, s8b⟩, s8c⟩⟩ := s6
  set m : ℝ := min p q with hD2
  -- 9. mun:lt-min z := 0, x := p, y := q, from D2, 7, 8
  have s9 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s7a, s8a⟩
  set x₁ : ℝ := a + m / 2 with hD3
  -- 10. inequalities
  have s10 : 0 < m / 2 := by linarith only [s9]
  -- 11. inequalities
  have s11 : m / 2 < m := by linarith only [s10]
  -- 12. algebra, from D3
  have s12 : x₁ - a = m / 2 := by
    simp only [hD3] at ⊢
    ring1
  -- 13. calculation
  have r1459_1 : 0 ≤ m / 2 := by linarith only [s10]
  have s13 : abs (x₁ - a) = m / 2 := by
    calc abs (x₁ - a) = abs (m / 2) := congrArg (fun t : ℝ => abs t) s12
      _ = m / 2 := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := m / 2)) r1459_1
  -- 14. transitivity, from 10, 13
  have s14 : 0 < abs (x₁ - a) := by exact LT.lt.trans_eq s10 s13.symm
  -- 15. transitivity, from 13, 11
  have s15 : abs (x₁ - a) < m := by exact Eq.trans_lt s13 s11
  -- 16. mun:lt-min z := |x₁ − a|, x := p, y := q, from D2, 15
  have s16a : abs (x₁ - a) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - a)) (x := p) (y := q))).mp s15).1
  have s16b : abs (x₁ - a) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - a)) (x := p) (y := q))).mp s15).2
  -- 17. mun:punctured-interval-member x := x₁, δ := p, from 14, 16
  have s17 : x₁ ∈ (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := x₁) (a := a) (δ := p) ⟨s14, s16a⟩)
  -- 18. mun:in-subset, from 7, 17
  have s18 : x₁ ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (a - p) (a + p) : Set ℝ) \ ({a} : Set ℝ)) (Y := D) (u := x₁) s7b s17)
  -- 19. substitute
  have s19 : x₁ ∈ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
    have row1 : x₁ ∈ D := Eq.subst (motive := (fun t : Set ℝ => x₁ ∈ t)) c1 s18
    exact row1
  -- 20. instantiate x := x₁ in line 7, from 14, 16
  have s20 : abs (f x₁ - L) < (M - L) / 3 := by exact (s7c x₁ ⟨s14, s16a⟩)
  -- 21. instantiate x := x₁ in line 8, from 14, 16
  have s21 : abs (f x₁ - M) < (M - L) / 3 := by exact (s8c x₁ ⟨s14, s16b⟩)
  -- 22. mun:abs-difference-lt x := f(x₁), c := L, δ := (M − L)/3, from 20
  have s22 : f x₁ < L + (M - L) / 3 := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x₁) (c := L) (δ := (M - L) / 3))).mp s20).2
  -- 23. mun:abs-difference-lt x := f(x₁), c := M, δ := (M − L)/3, from 21
  have s23 : M - (M - L) / 3 < f x₁ := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x₁) (c := M) (δ := (M - L) / 3))).mp s21).1
  -- 24. transitivity, from 23, 22
  have s24 : M - (M - L) / 3 < L + (M - L) / 3 := by exact lt_trans s23 s22
  -- 25. inequalities
  have s25 : M ≤ L := by linarith only [s24]
  exact hS s25

end Parley.Stdlib.Limits.LimitOrder
