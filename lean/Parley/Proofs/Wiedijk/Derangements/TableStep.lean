module

public import Counting
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.TableStep

lemma table_step (b : ℤ) (hH1 : 0 ≤ b) (m : ℤ) (hH2 : 0 ≤ m) (T : ℤ → ℤ → ℤ) (hD1 : ∀ b : ℤ, 0 ≤ b → (∀ m : ℤ, 0 ≤ m → T b m = (∑ j ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℤ) * (LeanBridges.Counting.factorial (m + (b - j)) : ℤ) : ℤ)))) :
    T (b + 1) m = T b (m + 1) - T b m := by
  set! u : ℤ → ℝ := fun j : ℤ => (-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) with hD2
  set! w : ℤ → ℝ := fun j : ℤ => (-1) ^ j.toNat * (LeanBridges.Counting.choose b (j - 1) : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) with hD3
  set! t : ℤ → ℝ := fun j : ℤ => (-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial (m + (b - j)) : ℝ) with hD4
  set! v : ℤ → ℝ := fun j : ℤ => (-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial (m + 1 + (b - j)) : ℝ) with hD5
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. mun:function-into, from 1
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. mun:function-into, from 3
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. mun:function-into, from 5
  -- 7. proof
  -- what this block shows, Lean's types give
  -- 8. mun:function-into, from 7
  -- 9. proof
  -- what this block shows, Lean's types give
  -- 10. proof
  have s10 : ∀ j : ℤ, j ∈ Finset.Icc 0 b → u j = v j := by
    intro j hK6
    have hK6_bounds := Finset.mem_Icc.mp hK6
    -- 10.1. mun:range-extended, from K6
    have s10_1 : j ∈ Finset.Icc (0 : ℤ) (b + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_extended (a := (0 : ℤ)) (b := b) (k := j) hK6)
    -- 10.2. algebra
    have s10_2 : m + (b + 1 - j) = m + 1 + (b - j) := by ring1
    -- 10.3. calculation
    have r1796_1 : j ∈ Finset.Icc (0 : ℤ) (b + 1) := by exact s10_1
    have r1796_2 : j ∈ Finset.Icc (0 : ℤ) b := by exact hK6
    calc u j = (-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) := by simp (disch := omega) only [hD2]
      _ = (-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial (m + 1 + (b - j)) : ℝ) := congrArg (fun s : ℤ => (-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial s : ℝ)) s10_2
      _ = v j := by simp (disch := omega) only [hD5]
  -- 11. inequalities, from H1
  have s11 : 0 ≤ b + 1 := by linarith only [hH1]
  -- 12. inequalities
  have s12 : b + 1 ≤ b + 1 := by linarith
  -- 13. def:range-between, from 11, 12
  have s13 : b + 1 ∈ Finset.Icc (0 : ℤ) (b + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := b + 1) (a := (0 : ℤ)) (b := b + 1))).mpr ⟨s11, s12⟩
  -- 14. inequalities
  have s14 : b < b + 1 := by linarith
  -- 15. def:C, from 14
  have s15 : (LeanBridges.Counting.choose b (b + 1) : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.def_C_3 (n := b) hH1 (k := b + 1)) s14
  -- 16. algebra
  have s16 : b + 1 - (b + 1) = 0 := by ring1
  -- 17. calculation
  have r1822_1 : b + 1 ∈ Finset.Icc (0 : ℤ) (b + 1) := by exact s13
  have s17 : u (b + 1) = 0 := by
    calc u (b + 1) = (-1) ^ (b + 1).toNat * (LeanBridges.Counting.choose b (b + 1) : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - (b + 1))) : ℝ) := by simp (disch := omega) only [hD2]
      _ = (-1) ^ (b + 1).toNat * 0 * (LeanBridges.Counting.factorial (m + (b + 1 - (b + 1))) : ℝ) := by
          have e_w : (LeanBridges.Counting.choose b (b + 1) : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s15; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun s : ℝ => (-1) ^ (b + 1).toNat * s * (LeanBridges.Counting.factorial (m + (b + 1 - (b + 1))) : ℝ)) e_w
      _ = (-1) ^ (b + 1).toNat * 0 * (LeanBridges.Counting.factorial (m + 0) : ℝ) := congrArg (fun s : ℤ => (-1) ^ (b + 1).toNat * 0 * (LeanBridges.Counting.factorial (m + s) : ℝ)) s16
      _ = 0 := by
          refine (show (-1) ^ (b + 1).toNat * 0 * (LeanBridges.Counting.factorial (m + 0) : ℝ) = 0 ↔ (-1) ^ (b + 1).toNat * 0 * (LeanBridges.Counting.factorial m : ℝ) = 0 by simp only [add_zero]).mpr ?_
          ring1
  -- 18. calculation
  have s18 : (∑ j ∈ Finset.Icc (0 : ℤ) b, (v j : ℝ)) = (T b (m + 1) : ℝ) := by
    calc (∑ j ∈ Finset.Icc (0 : ℤ) b, (v j : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial (m + 1 + (b - j)) : ℝ) : ℝ)) := by simp (disch := omega) only [hD5]
      _ = (T b (m + 1) : ℝ) := by simp (disch := omega) only [hD1]; push_cast; norm_num
  -- 19. calculation
  have s19 : (∑ j ∈ Finset.Icc (0 : ℤ) b, (t j : ℝ)) = (T b m : ℝ) := by
    calc (∑ j ∈ Finset.Icc (0 : ℤ) b, (t j : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial (m + (b - j)) : ℝ) : ℝ)) := by simp (disch := omega) only [hD4]
      _ = (T b m : ℝ) := by simp (disch := omega) only [hD1]; push_cast; norm_num
  -- 20. mun:sum-real, from 8
  -- 21. substitute
  -- 22. mun:sum-termwise t := (j ∈ {0, …, b} ↦ u(j)), u := v, from 8, 10
  have s22 : (∑ j ∈ Finset.Icc (0 : ℤ) b, (u j : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) b, (v j : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun j : ℤ => u j)) (u := v) (a := (0 : ℤ)) (b := b) s10)
  -- 23. calculation
  have r1852_2 : b + 1 ∈ Finset.Icc (0 : ℤ) (b + 1) := by exact s13
  have s23 : (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (u j : ℝ)) = (T b (m + 1) : ℝ) := by
    calc (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (u j : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) b, (u j : ℝ)) + u (b + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_last (t := u) (n := b) hH1)
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) b, (u j : ℝ)) + 0 := congrArg (fun s : ℝ => (∑ j ∈ Finset.Icc (0 : ℤ) b, (u j : ℝ)) + s) s17
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) b, (v j : ℝ)) := by simpa only [add_zero, Int.cast_zero] using s22
      _ = (T b (m + 1) : ℝ) := s18
  -- 24. def:range-between, from 11
  have s24 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (b + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := (0 : ℤ)) (a := (0 : ℤ)) (b := b + 1))).mpr ⟨by norm_num, s11⟩
  -- 25. calculation
  have s25 : (LeanBridges.Counting.choose b (0 - 1 : ℤ) : ℤ) = 0 := by
    calc (LeanBridges.Counting.choose b (0 - 1 : ℤ) : ℤ) = (LeanBridges.Counting.choose b (-1 : ℤ) : ℤ) := by norm_num
      _ = 0 := by exact (Parley.Items.Stdlib.Counting.def_C_1 (n := b) hH1)
  -- 26. calculation
  have r1869_1 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (b + 1) := by exact s24
  have s26 : w 0 = 0 := by
    calc w 0 = (-1) ^ 0 * (LeanBridges.Counting.choose b (0 - 1 : ℤ) : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - 0)) : ℝ) := by simp (disch := omega) only [hD3, Int.reduceToNat]
      _ = (-1) ^ 0 * 0 * (LeanBridges.Counting.factorial (m + (b + 1 - 0)) : ℝ) := by
          have e_w : (LeanBridges.Counting.choose b (0 - 1 : ℤ) : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s25; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun s : ℝ => (-1) ^ 0 * s * (LeanBridges.Counting.factorial (m + (b + 1 - 0)) : ℝ)) e_w
      _ = 0 := by
          refine (show (-1) ^ 0 * 0 * (LeanBridges.Counting.factorial (m + (b + 1 - 0)) : ℝ) = 0 ↔ (-1) ^ 0 * 0 * (LeanBridges.Counting.factorial (m + (b + 1)) : ℝ) = 0 by simp only [sub_zero]).mpr ?_
          ring1
  -- 27. proof
  have s27 : ∀ j : ℤ, j ∈ Finset.Icc 1 (b + 1) → j - 1 ∈ Finset.Icc (0 : ℤ) b := by
    intro j hK7
    have hK7_bounds := Finset.mem_Icc.mp hK7
    -- 27.1. mun:range-bounds, from K7
    have s27_1a : 1 ≤ j := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (1 : ℤ)) (b := b + 1) (k := j) hK7)
    have s27_1b : j ≤ b + 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := b + 1) (k := j) hK7)
    -- 27.2. inequalities, from 27.1
    have s27_2 : 0 ≤ j - 1 := by linarith only [s27_1a]
    -- 27.3. inequalities, from 27.1
    have s27_3 : j - 1 ≤ b := by linarith only [s27_1b]
    -- 27.4. def:range-between, from 27.2, 27.3
    exact ((Parley.Items.Stdlib.Sums.def_range_between (k := j - 1) (a := (0 : ℤ)) (b := b))).mpr ⟨s27_2, s27_3⟩
  -- 28. proof
  have s28 : ∀ j : ℤ, j ∈ Finset.Icc 1 (b + 1) → w j = -1 * t (j - 1) := by
    intro j hK8
    have hK8_bounds := Finset.mem_Icc.mp hK8
    -- 28.1. mun:range-bounds, from K8
    have s28_1a : 1 ≤ j := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (1 : ℤ)) (b := b + 1) (k := j) hK8)
    have s28_1b : j ≤ b + 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := b + 1) (k := j) hK8)
    -- 28.2. restate 27
    have s28_2 : j - 1 ∈ Finset.Icc (0 : ℤ) b := by exact (s27 j hK8)
    -- 28.3. inequalities, from 28.1
    have s28_3 : 0 ≤ j := by linarith only [s28_1a]
    -- 28.4. def:range-between, from 28.1, 28.3
    have s28_4 : j ∈ Finset.Icc (0 : ℤ) (b + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := j) (a := (0 : ℤ)) (b := b + 1))).mpr ⟨s28_3, s28_1b⟩
    -- 28.5. def:range0, from 28.2
    have s28_5 : 0 ≤ j - 1 := by exact (((Parley.Items.Stdlib.Sums.def_range0 (k := j - 1) (n := b) hH1)).mp s28_2).1
    -- 28.6. mun:exponent-step a := −1, n := j − 1, from 28.5
    have s28_6 : ((-1) ^ (j - 1 + 1) : ℚ) = (-1) ^ (j - 1) * -1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (-1 : ℚ)) (m := j - 1) s28_5); simp only [parley_zpow_toNat (n := j - 1 + 1) (h := add_nonneg (s28_5) (by norm_num)), parley_zpow_toNat (n := j - 1) (h := s28_5)] at hyp ⊢; exact_mod_cast hyp)
    -- 28.7. algebra, from 28.6
    have s28_7 : ((-1) ^ j.toNat : ℚ) = (-1) ^ (j - 1) * -1 := by
      have n1 := s28_6
      simp only [parley_zpow_toNat (n := j - 1) (h := s28_5), parley_zpow_toNat (n := j - 1 + 1) (h := add_nonneg (s28_5) (by norm_num))] at n1
      simp only [parley_zpow_toNat (n := j - 1) (h := s28_5)]
      linear_combination (norm := ring_nf) n1
    -- 28.8. algebra
    have s28_8 : b + 1 - j = b - (j - 1) := by ring1
    -- 28.9. calculation
    have r1921_1 : j ∈ Finset.Icc (0 : ℤ) (b + 1) := by exact s28_4
    have r1921_2 : j - 1 ∈ Finset.Icc (0 : ℤ) b := by exact s28_2
    have r1921_3 : 0 ≤ b - (j - 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := b) (k := j - 1) s28_2)
    calc w j = (-1) ^ j.toNat * (LeanBridges.Counting.choose b (j - 1) : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) := by simp (disch := omega) only [hD3]
      _ = (-1) ^ (j - 1) * -1 * (LeanBridges.Counting.choose b (j - 1) : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) := by
          have e_w : ((-1) ^ j.toNat : ℝ) = (-1) ^ (j - 1) * -1 := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) s28_7; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun s : ℝ => s * (LeanBridges.Counting.choose b (j - 1) : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ)) e_w
      _ = (-1) ^ (j - 1) * -1 * (LeanBridges.Counting.choose b (j - 1) : ℝ) * (LeanBridges.Counting.factorial (m + (b - (j - 1))) : ℝ) := congrArg (fun s : ℤ => (-1) ^ (j - 1) * -1 * (LeanBridges.Counting.choose b (j - 1) : ℝ) * (LeanBridges.Counting.factorial (m + s) : ℝ)) s28_8
      _ = -1 * ((-1) ^ (j - 1) * (LeanBridges.Counting.choose b (j - 1) : ℝ) * (LeanBridges.Counting.factorial (m + (b - (j - 1))) : ℝ)) := by ring1
      _ = -1 * t (j - 1) := by simp (disch := omega) only [hD4, parley_zpow_toNat (n := j - 1) (h := s28_5)]
  -- 29. proof
  -- what this block shows, Lean's types give
  -- 30. proof
  -- what this block shows, Lean's types give
  -- 31. proof
  -- what this block shows, Lean's types give
  -- 32. mun:sum-real, from 30
  -- 33. mun:sum-termwise t := (j ∈ {1, …, b + 1} ↦ w(j)), u := (j ∈ {1, …, b + 1} ↦ (−1)·t(j − 1)), from 28
  have s33 : (∑ j ∈ Finset.Icc (1 : ℤ) (b + 1), (w j : ℝ)) = (∑ j ∈ Finset.Icc (1 : ℤ) (b + 1), (-1 * t (j - 1) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun j : ℤ => w j)) (u := (fun j : ℤ => -1 * t (j - 1))) (a := (1 : ℤ)) (b := b + 1) s28)
  -- 34. mun:sum-real, from 6
  -- 35. substitute
  -- 36. calculation
  have r1991_3 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (b + 1) := by exact s24
  have s36 : (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (w j : ℝ)) = -(T b m : ℝ) := by
    calc (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (w j : ℝ)) = w 0 + (∑ j ∈ Finset.Icc (1 : ℤ) (b + 1), (w j : ℝ)) := by simpa only [zero_add, Int.cast_zero, Int.cast_one] using (Parley.Items.Stdlib.Sums.mun_sum_first (t := w) (n := b + 1) (add_nonneg (hH1) (by norm_num)))
      _ = 0 + (∑ j ∈ Finset.Icc (1 : ℤ) (b + 1), (w j : ℝ)) := congrArg (fun s : ℝ => s + (∑ j ∈ Finset.Icc (1 : ℤ) (b + 1), (w j : ℝ))) s26
      _ = (∑ j ∈ Finset.Icc (1 : ℤ) (b + 1), (-1 * t (j - 1) : ℝ)) := by simpa only [zero_add, Int.cast_one] using s33
      _ = (∑ j ∈ Finset.Icc (0 : ℤ) b, (-1 * t j : ℝ)) := by
          have hI : (∑ k ∈ Finset.Icc (0 : ℤ) b, (-1 * t k : ℝ)) = (∑ k ∈ Finset.Icc (0 + 1 : ℤ) (b + 1), (-1 * t (k - 1) : ℝ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_shift (t := (fun j : ℤ => -1 * t j)) (a := (0 : ℤ)) (b := b) (c := (1 : ℤ))))
          simpa only [zero_add, Int.cast_zero, Int.cast_one] using hI.symm
      _ = -1 * (∑ j ∈ Finset.Icc (0 : ℤ) b, (t j : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled (t := t) (a := (0 : ℤ)) (b := b) (c := (-1 : ℝ))).symm
      _ = -1 * (T b m : ℝ) := congrArg (fun s : ℝ => -1 * s) s19
      _ = -(T b m : ℝ) := by ring1
  -- 37. proof
  have s37 : ∀ j : ℤ, j ∈ Finset.Icc 0 (b + 1) → u j + w j = (-1) ^ j.toNat * (LeanBridges.Counting.choose (b + 1) j : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) := by
    intro j hK12
    have hK12_bounds := Finset.mem_Icc.mp hK12
    -- 37.1. thm:pascal
    have s37_1 : (LeanBridges.Counting.choose b j : ℤ) + (LeanBridges.Counting.choose b (j - 1) : ℤ) = (LeanBridges.Counting.choose (b + 1) j : ℤ) := by exact (Parley.Items.Stdlib.Counting.thm_pascal (n := b) hH1 (k := j))
    -- 37.2. calculation
    have r2012_1 : 0 ≤ b + 1 - j := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := b + 1) (k := j) hK12)
    have r2012_2 : j ∈ Finset.Icc (0 : ℤ) (b + 1) := by exact hK12
    calc u j + w j = (-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) + w j := by simp (disch := omega) only [hD2]
      _ = (-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) + (-1) ^ j.toNat * (LeanBridges.Counting.choose b (j - 1) : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) := by simp (disch := omega) only [hD3]
      _ = (-1) ^ j.toNat * ((LeanBridges.Counting.choose b j : ℝ) + (LeanBridges.Counting.choose b (j - 1) : ℝ)) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) := by ring1
      _ = (-1) ^ j.toNat * (LeanBridges.Counting.choose (b + 1) j : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) := by
          have e_w : (LeanBridges.Counting.choose b j : ℝ) + (LeanBridges.Counting.choose b (j - 1) : ℝ) = (LeanBridges.Counting.choose (b + 1) j : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s37_1; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun s : ℝ => (-1) ^ j.toNat * s * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ)) e_w
  -- 38. proof
  -- what this block shows, Lean's types give
  -- 39. proof
  -- what this block shows, Lean's types give
  -- 40. mun:sum-termwise t := (j ∈ {0, …, b + 1} ↦ u(j) + w(j)), u := (j ∈ {0, …, b + 1} ↦ (−1)ʲ·C(b + 1, j)·(m + ((b + 1) − j))!), from 37
  have s40 : (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (u j + w j : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), ((-1) ^ j.toNat * (LeanBridges.Counting.choose (b + 1) j : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun j : ℤ => u j + w j)) (u := (fun j : ℤ => (-1) ^ j.toNat * (LeanBridges.Counting.choose (b + 1) j : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ))) (a := (0 : ℤ)) (b := b + 1) s37)
  -- 41. calculation
  rify
  calc (T (b + 1) m : ℝ) = (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), ((-1) ^ j.toNat * (LeanBridges.Counting.choose (b + 1) j : ℝ) * (LeanBridges.Counting.factorial (m + (b + 1 - j)) : ℝ) : ℝ)) := by simp (disch := omega) only [hD1]; push_cast; norm_num
    _ = (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (u j + w j : ℝ)) := s40.symm
    _ = (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (u j : ℝ)) + (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (w j : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_add (t := u) (u := w) (a := (0 : ℤ)) (b := b + 1))
    _ = (T b (m + 1) : ℝ) + (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (w j : ℝ)) := congrArg (fun s : ℝ => s + (∑ j ∈ Finset.Icc (0 : ℤ) (b + 1), (w j : ℝ))) s23
    _ = (T b (m + 1) : ℝ) + -(T b m : ℝ) := congrArg (fun s : ℝ => (T b (m + 1) : ℝ) + s) s36
    _ = (T b (m + 1) : ℝ) - (T b m : ℝ) := by ring1

end Parley.Proofs.Wiedijk.Derangements.TableStep
