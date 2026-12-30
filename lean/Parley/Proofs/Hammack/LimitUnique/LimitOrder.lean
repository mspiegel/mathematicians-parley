module

public import Batteries.Tactic.Init
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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

/-! Written from proofs/hammack/limit-unique.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.LimitUnique.LimitOrder

lemma limit_order (f : ℝ → ℝ) (c : ℝ) (L : ℝ) (M : ℝ) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - L) < ε))) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - M) < ε))) :
    M ≤ L := by
  -- the theorem. contradiction
  by_contra hS
  -- 1. inequalities, from S
  have s1 : L < M := by linarith only [hS]
  -- 2. inequalities
  have s2 : (M - L) / 3 > 0 := by linarith only [s1]
  -- 3. def:limit a := c, from H5
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - L) < ε)) := hH5
  -- 4. def:limit a := c, L := M, from H6
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - M) < ε)) := hH6
  -- 5. instantiate ε := (M − L)/3 in line 3, from 2
  have s5 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - L) < (M - L) / 3) := by exact (s3 ((M - L) / 3) s2)
  -- 6. instantiate ε := (M − L)/3 in line 4, from 2
  have s6 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - M) < (M - L) / 3) := by exact (s4 ((M - L) / 3) s2)
  -- 7. obtain p from line 5
  obtain ⟨p, ⟨⟨s7a, s7b⟩, s7c⟩⟩ := s5
  -- 8. obtain q from line 6
  obtain ⟨q, ⟨⟨s8a, s8b⟩, s8c⟩⟩ := s6
  set! m : ℝ := min p q with hD1
  -- 9. mun:lt-min z := 0, x := p, y := q, from D1, 7, 8
  have s9 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s7a, s8a⟩
  set! x₁ : ℝ := c + m / 2 with hD2
  -- 10. inequalities
  have s10 : 0 < m / 2 := by linarith only [s9]
  -- 11. inequalities
  have s11 : m / 2 < m := by linarith only [s10]
  -- 12. algebra, from D2
  have s12 : x₁ - c = m / 2 := by
    simp only [hD2] at ⊢
    ring1
  -- 13. calculation
  have r78_1 : 0 ≤ m / 2 := by linarith only [s10]
  have s13 : abs (x₁ - c) = m / 2 := by
    calc abs (x₁ - c) = abs (m / 2) := congrArg (fun t : ℝ => abs t) s12
      _ = m / 2 := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := m / 2)) r78_1
  -- 14. transitivity, from 10, 13
  have s14 : 0 < abs (x₁ - c) := by exact LT.lt.trans_eq s10 s13.symm
  -- 15. transitivity, from 13, 11
  have s15 : abs (x₁ - c) < m := by exact Eq.trans_lt s13 s11
  -- 16. mun:lt-min z := |x₁ − c|, x := p, y := q, from D1, 15
  have s16a : abs (x₁ - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - c)) (x := p) (y := q))).mp s15).1
  have s16b : abs (x₁ - c) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x₁ - c)) (x := p) (y := q))).mp s15).2
  -- 17. instantiate x := x₁ in line 7, from 14, 16
  have s17 : abs (f x₁ - L) < (M - L) / 3 := by exact (s7c x₁ ⟨s14, s16a⟩)
  -- 18. instantiate x := x₁ in line 8, from 14, 16
  have s18 : abs (f x₁ - M) < (M - L) / 3 := by exact (s8c x₁ ⟨s14, s16b⟩)
  -- 19. mun:abs-difference-lt x := f(x₁), c := L, δ := (M − L)/3, from 17
  have s19 : f x₁ < L + (M - L) / 3 := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x₁) (c := L) (δ := (M - L) / 3))).mp s17).2
  -- 20. mun:abs-difference-lt x := f(x₁), c := M, δ := (M − L)/3, from 18
  have s20 : M - (M - L) / 3 < f x₁ := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x₁) (c := M) (δ := (M - L) / 3))).mp s18).1
  -- 21. transitivity, from 20, 19
  have s21 : M - (M - L) / 3 < L + (M - L) / 3 := by exact lt_trans s20 s19
  -- 22. inequalities
  have s22 : M ≤ L := by linarith only [s21]
  exact hS s22

end Parley.Proofs.Hammack.LimitUnique.LimitOrder
