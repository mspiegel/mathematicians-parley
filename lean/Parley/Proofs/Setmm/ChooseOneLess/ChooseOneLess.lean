module

public import Counting
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/setmm/choose-one-less.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.ChooseOneLess.ChooseOneLess

theorem choose_one_less (N : ℤ) (hH1 : 0 ≤ N) :
    (LeanBridges.Counting.choose (N + 1) N : ℤ) = N + 1 := by
  -- 1. def:nat0 n := N
  have s1 : 0 < N ∨ N = 0 := by
    have hI : 0 < N ∨ N = 0 := by (have hyp := (((Parley.Items.Stdlib.Numbers.def_nat0 (n := N))).mp ⟨N, hH1, rfl⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
    exact hI
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. inequalities, from H1
    have s2_1a : 0 ≤ N := by linarith only [hH1]
    have s2_1b : N ≤ N + 1 := by linarith
    -- 2.2. def:range-between k := N, a := 0, b := N + 1, from 2.1
    have s2_2 : N ∈ Finset.Icc (0 : ℤ) (N + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := N) (a := (0 : ℤ)) (b := N + 1))).mpr ⟨s2_1a, s2_1b⟩
    -- 2.3. algebra
    have s2_3 : N + 1 - N = 1 := by ring1
    -- 2.4. calculation
    have s2_4 : (LeanBridges.Counting.factorial (N + 1 - N) : ℤ) = 1 := by
      calc (LeanBridges.Counting.factorial (N + 1 - N) : ℤ) = (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) s2_3; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = 1 := by exact Parley.Items.Stdlib.Counting.def_factorial_2
    -- 2.5. def:factorial n := N
    have s2_5 : (LeanBridges.Counting.factorial (N + 1) : ℤ) = (LeanBridges.Counting.factorial N : ℤ) * (N + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := N) hH1)
    -- 2.6. calculation
    have r41_1 : 0 ≤ N + 1 - N := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := N + 1) (k := N) s2_2)
    qify
    calc (LeanBridges.Counting.choose (N + 1) N : ℚ) = (LeanBridges.Counting.factorial (N + 1) : ℚ) / ((LeanBridges.Counting.factorial (N + 1 - N) : ℚ) * (LeanBridges.Counting.factorial N : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := N + 1) (add_nonneg (hH1) (by norm_num)) (k := N)) s2_2
      _ = (LeanBridges.Counting.factorial (N + 1) : ℚ) / (1 * (LeanBridges.Counting.factorial N : ℚ)) := by
          have e_w : (LeanBridges.Counting.factorial (N + 1 - N) : ℚ) = 1 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_4; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℚ => (LeanBridges.Counting.factorial (N + 1) : ℚ) / (t * (LeanBridges.Counting.factorial N : ℚ))) e_w
      _ = (LeanBridges.Counting.factorial N : ℚ) * ((N : ℚ) + 1) / (1 * (LeanBridges.Counting.factorial N : ℚ)) := by
          have e_w : (LeanBridges.Counting.factorial (N + 1) : ℚ) = (LeanBridges.Counting.factorial N : ℚ) * ((N : ℚ) + 1) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_5; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℚ => t / (1 * (LeanBridges.Counting.factorial N : ℚ))) e_w
      _ = (N : ℚ) + 1 := by
          refine (show (LeanBridges.Counting.factorial N : ℚ) * ((N : ℚ) + 1) / (1 * (LeanBridges.Counting.factorial N : ℚ)) = (N : ℚ) + 1 ↔ (LeanBridges.Counting.factorial N : ℚ) * ((N : ℚ) + 1) / (LeanBridges.Counting.factorial N : ℚ) = (N : ℚ) + 1 by simp only [one_mul]).mpr ?_
          have hz1 : (LeanBridges.Counting.factorial N : ℚ) ≠ 0 := (by exact_mod_cast (LeanBridges.Counting.factorial_nat (N) (le_trans (by norm_num) s2_1a)).ne'); field
  · skip
    -- 2.7. algebra, from C2
    have s2_7 : N + 1 = 1 := by linear_combination hC2
    -- 2.8. calculation
    calc (LeanBridges.Counting.choose (N + 1) N : ℤ) = (LeanBridges.Counting.choose (1 : ℤ) N : ℤ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.choose t N : ℤ)) s2_7; push_cast at hyp ⊢; exact_mod_cast hyp)
      _ = (LeanBridges.Counting.choose (1 : ℤ) (0 : ℤ) : ℤ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.choose (1 : ℤ) t : ℤ)) hC2; push_cast at hyp ⊢; exact_mod_cast hyp)
      _ = 1 := by exact (Parley.Items.Stdlib.Counting.mun_binomial_zero_index (n := (1 : ℤ)) (by norm_num))
      _ = N + 1 := s2_7.symm

end Parley.Proofs.Setmm.ChooseOneLess.ChooseOneLess
