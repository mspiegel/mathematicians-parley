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
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Hammack.LimitUnique.LimitUnfolded

/-! Written from proofs/hammack/limit-unique.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.LimitUnique.LimitOrder

lemma limit_order (f : ℝ → ℝ) (c : ℝ) (L : ℝ) (M : ℝ) (hH5 : Filter.Tendsto f (nhdsWithin c ((Set.univ : Set ℝ) \ {c})) (nhds L)) (hH6 : Filter.Tendsto f (nhdsWithin c ((Set.univ : Set ℝ) \ {c})) (nhds M)) :
    M ≤ L := by
  -- the theorem. contradiction
  by_contra hS
  -- 1. inequalities, from S
  have s1 : L < M := by linarith only [hS]
  -- 2. inequalities
  have s2 : (M - L) / 3 > 0 := by linarith only [s1]
  -- 3. lem:limit-unfolded D := ℝ, from H5
  have r51_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (f x - L) < ε)) := by
    have hI : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (f x - L) < ε)) := by (have h := ((Parley.Proofs.Hammack.LimitUnique.LimitUnfolded.limit_unfolded (D := (Set.univ : Set ℝ)) r51_1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) hH5)); simp only [Set.mem_univ, true_implies] at h; exact h)
    exact hI
  -- 4. lem:limit-unfolded D := ℝ, L := M, from H6
  have r55_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (f x - M) < ε)) := by
    have hI : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (f x - M) < ε)) := by (have h := ((Parley.Proofs.Hammack.LimitUnique.LimitUnfolded.limit_unfolded (D := (Set.univ : Set ℝ)) r55_1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := M) hH6)); simp only [Set.mem_univ, true_implies] at h; exact h)
    exact hI
  -- 5. instantiate ε := (M − L)/3 in line 3, from 2
  have s5 : ∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (f x - L) < (M - L) / 3) := by exact (s3 ((M - L) / 3) s2)
  -- 6. instantiate ε := (M − L)/3 in line 4, from 2
  have s6 : ∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, x ≠ c ∧ abs (x - c) < δ → abs (f x - M) < (M - L) / 3) := by exact (s4 ((M - L) / 3) s2)
  -- 7. obtain p from line 5
  obtain ⟨p, ⟨s7a, s7b⟩⟩ := s5
  -- 8. obtain q from line 6
  obtain ⟨q, ⟨s8a, s8b⟩⟩ := s6
  set m : ℝ := min p q with hD1
  -- 9. mun:lt-min z := 0, x := p, y := q, from 7, 8
  have s9 : 0 < min p q := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s7a, s8a⟩
  -- 10. mun:min-le x := p, y := q
  have s10a : min p q ≤ p := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_1 (x := p) (y := q))
  have s10b : min p q ≤ q := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_2 (x := p) (y := q))
  set x₁ : ℝ := c + m / 2 with hD2
  -- 11. inequalities, from D1, 9
  have s11 : 0 < m := by linarith only [s9, hD1]
  -- 12. inequalities
  have s12 : c < c + m / 2 := by linarith only [s11]
  -- 13. inequalities
  have s13 : c ≠ c + m / 2 := ne_of_lt (by linarith only [s12])
  -- 14. inequalities, from D2, 13
  have s14 : x₁ ≠ c := fun h => s13 (by linarith only [h, hD2])
  -- 15. inequalities
  have s15 : c + m / 2 < c + m := by linarith only [s11]
  -- 16. inequalities, from D1, 10
  have s16 : m ≤ p := by linarith only [s10a, hD1]
  -- 17. inequalities, from D1, 10
  have s17 : m ≤ q := by linarith only [s10b, hD1]
  -- 18. inequalities
  have s18 : c + m ≤ c + p := by linarith only [s16]
  -- 19. inequalities
  have s19 : c + m ≤ c + q := by linarith only [s17]
  -- 20. transitivity, from 15, 18
  have s20 : c + m / 2 < c + p := by exact lt_of_lt_of_le s15 s18
  -- 21. transitivity, from 15, 19
  have s21 : c + m / 2 < c + q := by exact lt_of_lt_of_le s15 s19
  -- 22. inequalities
  have s22 : c - p < c := by linarith only [s7a]
  -- 23. inequalities
  have s23 : c - q < c := by linarith only [s8a]
  -- 24. transitivity, from 22, 12
  have s24 : c - p < c + m / 2 := by exact lt_trans s22 s12
  -- 25. transitivity, from 23, 12
  have s25 : c - q < c + m / 2 := by exact lt_trans s23 s12
  -- 26. inequalities, from D2, 20, 24
  have s26 : c - p < x₁ ∧ x₁ < c + p := ⟨by linarith only [s24, hD2], by linarith only [s20, hD2]⟩
  -- 27. inequalities, from D2, 21, 25
  have s27 : c - q < x₁ ∧ x₁ < c + q := ⟨by linarith only [s25, hD2], by linarith only [s21, hD2]⟩
  -- 28. mun:abs-difference-lt x := x₁, δ := p, from 26
  have s28 : abs (x₁ - c) < p := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x₁) (c := c) (δ := p))).mpr ⟨s26.1, s26.2⟩
  -- 29. mun:abs-difference-lt x := x₁, δ := q, from 27
  have s29 : abs (x₁ - c) < q := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x₁) (c := c) (δ := q))).mpr ⟨s27.1, s27.2⟩
  -- 30. instantiate x := x₁ in line 7, from 14, 28
  have s30 : abs (f x₁ - L) < (M - L) / 3 := by exact (s7b x₁ ⟨s14, s28⟩)
  -- 31. instantiate x := x₁ in line 8, from 14, 29
  have s31 : abs (f x₁ - M) < (M - L) / 3 := by exact (s8b x₁ ⟨s14, s29⟩)
  -- 32. mun:abs-difference-lt x := f(x₁), c := L, δ := (M − L)/3, from 30
  have s32 : f x₁ < L + (M - L) / 3 := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x₁) (c := L) (δ := (M - L) / 3))).mp s30).2
  -- 33. mun:abs-difference-lt x := f(x₁), c := M, δ := (M − L)/3, from 31
  have s33 : M - (M - L) / 3 < f x₁ := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x₁) (c := M) (δ := (M - L) / 3))).mp s31).1
  -- 34. transitivity, from 33, 32
  have s34 : M - (M - L) / 3 < L + (M - L) / 3 := by exact lt_trans s33 s32
  -- 35. inequalities
  have s35 : M ≤ L := by linarith only [s34]
  exact hS s35

end Parley.Proofs.Hammack.LimitUnique.LimitOrder
