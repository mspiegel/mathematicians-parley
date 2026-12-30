module

public import Batteries.Tactic.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Integrals
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Integrals.DivisionExists
public import Parley.Stdlib.Integrals.ShorterDivision
public import Parley.Stdlib.Sums.StepEnds

/-! Written from corpus/stdlib/integrals.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Integrals.IntegralOrder

theorem integral_order (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (D : Set ℝ) (hH4 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH5 : E ⊆ (Set.univ : Set ℝ)) (hH6 : (Set.Icc a b : Set ℝ) ⊆ D) (hH7 : (Set.Icc a b : Set ℝ) ⊆ E) (f : ℝ → ℝ) (hH8 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH9 : Set.MapsTo g E (Set.univ : Set ℝ)) (hH10 : ∀ u ∈ (Set.Icc a b : Set ℝ), f u ≤ g u) (I : ℝ) (J : ℝ) (hH13 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ D) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) (hH14 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ E) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - J) < ε))))) :
    I ≤ J := by
  -- the theorem. contradiction
  by_contra hS
  -- 1. inequalities, from S
  have s1 : J < I := by linarith only [hS]
  -- 2. inequalities
  have s2 : (I - J) / 3 > 0 := by linarith only [s1]
  -- 3. D2, from H13
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ D) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε)))) := hH13
  -- 4. D2 f := g, I := J, from H14
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ E) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - J) < ε)))) := hH14
  -- 5. instantiate ε := (I − J)/3 in line 3, from 2
  have s5 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ D) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < (I - J) / 3))) := by exact (s3 ((I - J) / 3) s2)
  -- 6. instantiate ε := (I − J)/3 in line 4, from 2
  have s6 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ E) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - J) < (I - J) / 3))) := by exact (s4 ((I - J) / 3) s2)
  -- 7. obtain p from line 5
  obtain ⟨p, ⟨⟨s7a, s7b⟩, s7c⟩⟩ := s5
  -- 8. obtain q from line 6
  obtain ⟨q, ⟨⟨s8a, s8b⟩, s8c⟩⟩ := s6
  set! m : ℝ := min p q with hD4
  -- 9. mun:lt-min z := 0, x := p, y := q, from D4, 7, 8
  have s9 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s7a, s8a⟩
  -- 10. mun:min-le x := p, y := q, from D4
  have s10a : m ≤ p := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_1 (x := p) (y := q))
  have s10b : m ≤ q := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_2 (x := p) (y := q))
  -- 11. obtain n, x: thm:division-exists δ := m, from H3, 9
  obtain ⟨n, s11a, x, s11b, s11c⟩ := (Parley.Stdlib.Integrals.DivisionExists.division_exists (a := a) (b := b) hH3 (δ := m) s9)
  -- 12. thm:shorter-division, from 10, 11
  have s12 : (x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < p) := by exact (Parley.Stdlib.Integrals.ShorterDivision.shorter_division (a := a) (b := b) (n := n) s11a (p := x) s11b (δ := m) (γ := p) s10a s11c)
  -- 13. thm:shorter-division, from 10, 11
  have s13 : (x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < q) := by exact (Parley.Stdlib.Integrals.ShorterDivision.shorter_division (a := a) (b := b) (n := n) s11a (p := x) s11b (δ := m) (γ := q) s10b s11c)
  -- 14. D1, from 11
  have s14 : (x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < m) := ⟨⟨s11c.1.1, s11c.1.2⟩, s11c.2⟩
  set! t : ℤ → ℝ := fun k : ℤ => x k with hD5
  -- 15. mun:interval-real
  have s15 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 16. proof
  have s16 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → x k ∈ (Set.Icc a b : Set ℝ) := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 16.1. mun:step-ends, from K1
    have s16_1a : k ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.StepEnds.step_ends (n := n) s11a (k := k) hK1).1
    have s16_1b : k - 1 ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.StepEnds.step_ends (n := n) s11a (k := k) hK1).2
    -- 16.2. mun:function-value f := x, x := k, from 16.1
    exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.Icc (0 : ℤ) n : Set ℤ)) (E := (Set.Icc a b : Set ℝ)) (f := x) (x := k) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s16_1a) s11b)
  -- 17. proof
  have s17 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → t k ∈ (Set.Icc a b : Set ℝ) := by
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 17.1. instantiate k := k in line 16, from K2
    have s17_1 : x k ∈ (Set.Icc a b : Set ℝ) := by exact (s16 k hK2)
    -- 17.2. D5, from K2
    have s17_2 : t k = x k := by simp (disch := omega) only [hD5]
    -- 17.3. substitute t(k) = x(k) (line 17.2) into line 17.1
    exact Eq.subst (motive := (fun u : ℝ => u ∈ (Set.Icc a b : Set ℝ))) s17_2.symm s17_1
  -- 18. mun:function-into, from 17
  have s18 : Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := t) (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (Y := (Set.Icc a b : Set ℝ)) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s17))
  -- 19. proof
  -- what this block shows, Lean's types give
  -- 20. proof
  have s20 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k := by
    intro k hK4
    have hK4_bounds := Finset.mem_Icc.mp hK4
    -- 20.1. mun:step-ends, from K4
    have s20_1a : k ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.StepEnds.step_ends (n := n) s11a (k := k) hK4).1
    have s20_1b : k - 1 ∈ Finset.Icc (0 : ℤ) n := by exact (Parley.Stdlib.Sums.StepEnds.step_ends (n := n) s11a (k := k) hK4).2
    -- 20.2. mun:in-subset, from 15
    have r376_1 : x k ∈ (Set.Icc a b : Set ℝ) := s11b (Finset.mem_Icc.mp s20_1a)
    -- 20.3. mun:in-subset, from 15
    have r380_1 : x (k - 1) ∈ (Set.Icc a b : Set ℝ) := s11b (Finset.mem_Icc.mp s20_1b)
    -- 20.4. instantiate k := k in line 14, from K4
    have s20_4 : 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < m := by exact (s14.2 k hK4)
    -- 20.5. inequalities
    have s20_5 : x (k - 1) ≤ x k := by linarith only [s20_4.1]
    -- 20.6. inequalities
    have s20_6 : x k ≤ x k := by linarith
    -- 20.7. D5, from K4
    have s20_7 : t k = x k := by simp (disch := omega) only [hD5]
    -- 20.8. substitute t(k) = x(k) (line 20.7) into line 20.5
    have s20_8 : x (k - 1) ≤ t k := Eq.subst (motive := (fun u : ℝ => x (k - 1) ≤ u)) s20_7.symm s20_5
    -- 20.9. substitute t(k) = x(k) (line 20.7) into line 20.6
    have s20_9 : t k ≤ x k := Eq.subst (motive := (fun u : ℝ => u ≤ x k)) s20_7.symm s20_6
    -- 20.10. join 20.8, 20.9
    exact ⟨s20_8, s20_9⟩
  -- 21. instantiate n := n, x := x, t := t in line 7, from 11, 12, 18, 20
  have s21 : abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < (I - J) / 3 := by exact (s7c n s11a x s11b t s18 ⟨s12, s20⟩)
  -- 22. instantiate n := n, x := x, t := t in line 8, from 11, 13, 18, 20
  have s22 : abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ)) - J) < (I - J) / 3 := by exact (s8c n s11a x s11b t s18 ⟨s13, s20⟩)
  -- 23. proof
  -- what this block shows, Lean's types give
  -- 24. proof
  -- what this block shows, Lean's types give
  -- 25. proof
  have s25 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → f (t k) * (x k - x (k - 1)) ≤ g (t k) * (x k - x (k - 1)) := by
    intro k hK7
    have hK7_bounds := Finset.mem_Icc.mp hK7
    -- 25.1. mun:function-value f := t, x := k, from K7, 18
    have s25_1 : t k ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.Icc (1 : ℤ) n : Set ℤ)) (E := (Set.Icc a b : Set ℝ)) (f := t) (x := k) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using hK7) s18)
    -- 25.2. instantiate u := t(k) in H10, from 25.1
    have s25_2 : f (t k) ≤ g (t k) := by exact (hH10 (t k) s25_1)
    -- 25.3. instantiate k := k in line 19, from K7
    -- 25.4. instantiate k := k in line 14, from K7
    have s25_4 : 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < m := by exact (s14.2 k hK7)
    -- 25.5. membership, from H8
    have r454_1 : t k ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := t k) hH6 s25_1)
    -- 25.6. membership, from H9
    have r458_1 : t k ∈ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := E) (u := t k) hH7 s25_1)
    -- 25.7. mun:multiply-le-nonneg x := f(t(k)), y := g(t(k)), c := x(k) − x(k − 1), from 25.2, 25.3, 25.4
    exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := f (t k)) (y := g (t k)) (c := x k - x (k - 1)) s25_2 s25_4.1)
  set! A : ℝ := ∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ) with hD6
  set! B : ℝ := ∑ k ∈ Finset.Icc (1 : ℤ) n, (g (t k) * (x k - x (k - 1)) : ℝ) with hD7
  -- 26. mun:sum-le a := 1, b := n, from D6, D7, 23, 24, 25
  have s26 : A ≤ B := by exact (Parley.Items.Stdlib.Sums.mun_sum_le (t := (fun k : ℤ => f (t k) * (x k - x (k - 1)))) (u := (fun k : ℤ => g (t k) * (x k - x (k - 1)))) (a := (1 : ℤ)) (b := n) s25)
  -- 27. substitute A = Σ(k = 1 to n) f(t(k))·(x(k) − x(k − 1)) (D6) into line 21
  have s27 : abs (A - I) < (I - J) / 3 := Eq.subst (motive := (fun u : ℝ => abs (u - I) < (I - J) / 3)) hD6.symm s21
  -- 28. substitute B = Σ(k = 1 to n) g(t(k))·(x(k) − x(k − 1)) (D7) into line 22
  have s28 : abs (B - J) < (I - J) / 3 := Eq.subst (motive := (fun u : ℝ => abs (u - J) < (I - J) / 3)) hD7.symm s22
  -- 29. mun:abs-difference-lt x := A, c := I, δ := (I − J)/3, from 27
  have s29 : I - (I - J) / 3 < A := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := A) (c := I) (δ := (I - J) / 3))).mp s27).1
  -- 30. mun:abs-difference-lt x := B, c := J, δ := (I − J)/3, from 28
  have s30 : B < J + (I - J) / 3 := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := B) (c := J) (δ := (I - J) / 3))).mp s28).2
  -- 31. transitivity, from 29, 26, 30
  have s31 : I - (I - J) / 3 < J + (I - J) / 3 := by exact lt_trans (lt_of_lt_of_le s29 s26) s30
  -- 32. inequalities
  have s32 : I ≤ J := by linarith only [s31]
  exact hS s32

end Parley.Stdlib.Integrals.IntegralOrder
