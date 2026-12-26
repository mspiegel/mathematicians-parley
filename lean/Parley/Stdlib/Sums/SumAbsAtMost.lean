module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Numbers.AbsBounds

/-! Written from corpus/stdlib/sums.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sums.SumAbsAtMost

theorem sum_abs_at_most (a : ℤ) (b : ℤ) (t : ℤ → ℝ) (u : ℤ → ℝ) (hH5 : ∀ k : ℤ, k ∈ Finset.Icc a b → abs (t k) ≤ u k) :
    abs (∑ k ∈ Finset.Icc a b, (t k : ℝ)) ≤ (∑ k ∈ Finset.Icc a b, (u k : ℝ)) := by
  -- 1. proof
  have s1 : ∀ k : ℤ, k ∈ Finset.Icc a b → t k ≤ u k := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 1.1. instantiate k := k in H5, from K1
    have s1_1 : abs (t k) ≤ u k := by exact (hH5 k hK1)
    -- 1.2. mun:abs-bounds x := t(k)
    have s1_2 : t k ≤ abs (t k) := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := t k)).1
    -- 1.3. transitivity, from 1.1, 1.2
    exact le_trans s1_2 s1_1
  -- 2. proof
  have s2 : ∀ k : ℤ, k ∈ Finset.Icc a b → -1 * u k ≤ t k := by
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 2.1. instantiate k := k in H5, from K2
    have s2_1 : abs (t k) ≤ u k := by exact (hH5 k hK2)
    -- 2.2. mun:abs-bounds x := t(k)
    have s2_2 : -t k ≤ abs (t k) := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := t k)).2
    -- 2.3. transitivity, from 2.1, 2.2
    have s2_3 : -t k ≤ u k := by exact le_trans s2_2 s2_1
    -- 2.4. inequalities
    linarith only [s2_3]
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. mun:sum-le, from 1
  have s4 : (∑ k ∈ Finset.Icc a b, (t k : ℝ)) ≤ (∑ k ∈ Finset.Icc a b, (u k : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_le (t := t) (u := u) (a := a) (b := b) s1)
  -- 5. mun:sum-le t := (k ∈ {a, …, b} ↦ (−1)·u(k)), u := t, from 2
  have s5 : (∑ k ∈ Finset.Icc a b, (-1 * u k : ℝ)) ≤ (∑ k ∈ Finset.Icc a b, (t k : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_le (t := (fun k : ℤ => -1 * u k)) (u := t) (a := a) (b := b) s2)
  -- 6. mun:sum-scaled c := −1, t := u
  have s6 : -1 * (∑ k ∈ Finset.Icc a b, (u k : ℝ)) = (∑ k ∈ Finset.Icc a b, (-1 * u k : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled (t := u) (a := a) (b := b) (c := (-1 : ℝ)))
  -- 7. calculation
  have s7 : 0 - (∑ k ∈ Finset.Icc a b, (u k : ℝ)) ≤ (∑ k ∈ Finset.Icc a b, (t k : ℝ)) := by
    calc 0 - (∑ k ∈ Finset.Icc a b, (u k : ℝ)) = -1 * (∑ k ∈ Finset.Icc a b, (u k : ℝ)) := by ring1
      _ = (∑ k ∈ Finset.Icc a b, (-1 * u k : ℝ)) := s6
      _ ≤ (∑ k ∈ Finset.Icc a b, (t k : ℝ)) := s5
  -- 8. inequalities, from 4
  have s8 : (∑ k ∈ Finset.Icc a b, (t k : ℝ)) ≤ 0 + (∑ k ∈ Finset.Icc a b, (u k : ℝ)) := by
    refine (show (∑ k ∈ Finset.Icc a b, (t k : ℝ)) ≤ 0 + (∑ k ∈ Finset.Icc a b, (u k : ℝ)) ↔ (∑ k ∈ Finset.Icc a b, (t k : ℝ)) ≤ (∑ k ∈ Finset.Icc a b, (u k : ℝ)) by simp only [zero_add]).mpr ?_
    linarith only [s4]
  -- 9. mun:abs-difference-le x := Σ(k = a to b) t(k), c := 0, δ := Σ(k = a to b) u(k), from 7, 8
  have s9 : abs ((∑ k ∈ Finset.Icc a b, (t k : ℝ)) - 0) ≤ (∑ k ∈ Finset.Icc a b, (u k : ℝ)) := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_le (x := ∑ k ∈ Finset.Icc a b, (t k : ℝ)) (c := (0 : ℝ)) (δ := ∑ k ∈ Finset.Icc a b, (u k : ℝ)))).mpr ⟨s7, s8⟩
  -- 10. algebra
  have s10 : (∑ k ∈ Finset.Icc a b, (t k : ℝ)) - 0 = (∑ k ∈ Finset.Icc a b, (t k : ℝ)) := by
    refine (show (∑ k ∈ Finset.Icc a b, (t k : ℝ)) - 0 = (∑ k ∈ Finset.Icc a b, (t k : ℝ)) ↔ (∑ k ∈ Finset.Icc a b, (t k : ℝ)) = (∑ k ∈ Finset.Icc a b, (t k : ℝ)) by simp only [sub_zero]).mpr ?_
    ring1
  -- 11. substitute Σ(k = a to b) t(k) − 0 = Σ(k = a to b) t(k) (line 10) into line 9
  exact Eq.subst (motive := (fun w : ℝ => abs w ≤ (∑ k ∈ Finset.Icc a b, (u k : ℝ)))) s10 s9

end Parley.Stdlib.Sums.SumAbsAtMost
