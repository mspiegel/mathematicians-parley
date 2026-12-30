module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Basel.SumInPairs

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.SumInPairsOverARange

lemma sum_in_pairs_over_a_range (m : ℤ) (hH1 : 0 ≤ m) (t : ℤ → ℂ) :
    (∑ k ∈ Finset.Icc (0 : ℤ) (2 * m + 1), (t k : ℂ)) = (∑ j ∈ Finset.Icc (0 : ℤ) m, (t (2 * j) + t (2 * j + 1) : ℂ)) := by
  set! f : ℤ → ℂ := fun k : ℤ => @ite _ (k ∈ Finset.Icc (0 : ℤ) (2 * m + 1)) (Classical.propDecidable (k ∈ Finset.Icc (0 : ℤ) (2 * m + 1))) (t k) 0 with hD1
  -- 1. proof
  have s1 : ∀ k : ℤ, k ∈ Finset.Icc 0 (2 * m + 1) → f k = t k := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 1.1. D1, from K1
    simp (disch := omega) only [hD1, ↓ite_eq_left hK1]
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. mun:function-into, from 2
  -- 4. proof
  have s4 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → f (2 * j) + f (2 * j + 1) = t (2 * j) + t (2 * j + 1) := by
    intro j hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    -- 4.1. mun:range-bounds, from K3
    have s4_1 : j ≤ m := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := m) (k := j) hK3)
    -- 4.2. inequalities
    have s4_2 : 2 * j + 1 ≤ 2 * m + 1 := by linarith only [s4_1]
    -- 4.3. inequalities, from 4.2
    have s4_3 : 2 * j ≤ 2 * m + 1 := by linarith only [s4_2]
    -- 4.4. def:range0, from 4.3
    have s4_4 : 2 * j ∈ Finset.Icc (0 : ℤ) (2 * m + 1) := ((Parley.Items.Stdlib.Sums.def_range0 (k := 2 * j) (n := 2 * m + 1) (add_nonneg (mul_nonneg (by norm_num) (hH1)) (by norm_num)))).mpr ⟨mul_nonneg (by norm_num) (le_trans (by norm_num) (Finset.mem_Icc.mp hK3).1), s4_3⟩
    -- 4.5. def:range0, from 4.2
    have s4_5 : 2 * j + 1 ∈ Finset.Icc (0 : ℤ) (2 * m + 1) := ((Parley.Items.Stdlib.Sums.def_range0 (k := 2 * j + 1) (n := 2 * m + 1) (add_nonneg (mul_nonneg (by norm_num) (hH1)) (by norm_num)))).mpr ⟨add_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (Finset.mem_Icc.mp hK3).1)) (by norm_num), s4_2⟩
    -- 4.6. instantiate k := 2j in line 1, from 4.4
    have s4_6 : f (2 * j) = t (2 * j) := by exact (s1 (2 * j) s4_4)
    -- 4.7. instantiate k := 2j + 1 in line 1, from 4.5
    have s4_7 : f (2 * j + 1) = t (2 * j + 1) := by exact (s1 (2 * j + 1) s4_5)
    -- 4.8. calculation
    calc f (2 * j) + f (2 * j + 1) = t (2 * j) + f (2 * j + 1) := congrArg (fun u : ℂ => u + f (2 * j + 1)) s4_6
      _ = t (2 * j) + t (2 * j + 1) := congrArg (fun u : ℂ => t (2 * j) + u) s4_7
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. proof
  -- what this block shows, Lean's types give
  -- 7. calculation
  calc (∑ k ∈ Finset.Icc (0 : ℤ) (2 * m + 1), (t k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (2 * m + 1), (f k : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := t) (u := f) (a := (0 : ℤ)) (b := 2 * m + 1) (fun k h_k => (s1 k h_k).symm))
    _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, (f (2 * j) + f (2 * j + 1) : ℂ)) := by exact (Parley.Proofs.Wiedijk.Basel.SumInPairs.sum_in_pairs (f := f) (m := m) hH1)
    _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, (t (2 * j) + t (2 * j + 1) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun j : ℤ => f (2 * j) + f (2 * j + 1))) (u := (fun j : ℤ => t (2 * j) + t (2 * j + 1))) (a := (0 : ℤ)) (b := m) s4)

end Parley.Proofs.Wiedijk.Basel.SumInPairsOverARange
