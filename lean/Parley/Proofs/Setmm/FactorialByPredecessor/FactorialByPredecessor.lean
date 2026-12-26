module

public import Counting
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/setmm/factorial-by-predecessor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.FactorialByPredecessor.FactorialByPredecessor

theorem factorial_by_predecessor (N : ℤ) (hH1 : 0 < N) :
    (LeanBridges.Counting.factorial N : ℤ) = (LeanBridges.Counting.factorial (N - 1) : ℤ) * N := by
  -- 1. mun:nat-minus-one n := N
  have s1 : 0 ≤ N - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := N) hH1)
  -- 2. def:nat0 n := N − 1, from 1
  have s2 : 0 < N - 1 ∨ N - 1 = 0 := by
    have hI : 0 < N - 1 ∨ N - 1 = 0 := by (have hyp := (((Parley.Items.Stdlib.Numbers.def_nat0 (n := N - 1))).mp ⟨N - 1, s1, rfl⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
    exact hI
  -- 3. cases, from 2
  rcases s2 with hC1 | hC2
  · skip
    -- 3.1. algebra
    have s3_1 : N - 1 + 1 = N := by ring1
    -- 3.2. calculation
    calc (LeanBridges.Counting.factorial N : ℤ) = (LeanBridges.Counting.factorial (N - 1 + 1) : ℤ) := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) s3_1.symm
      _ = (LeanBridges.Counting.factorial (N - 1) : ℤ) * (N - 1 + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := N - 1) (le_of_lt hC1))
      _ = (LeanBridges.Counting.factorial (N - 1) : ℤ) * N := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial (N - 1) : ℤ) * t) s3_1
  · skip
    -- 3.3. algebra, from C2
    have s3_3 : N = 1 := by linear_combination hC2
    -- 3.4. calculation
    have s3_4 : (LeanBridges.Counting.factorial (N - 1) : ℤ) = 1 := by
      calc (LeanBridges.Counting.factorial (N - 1) : ℤ) = (LeanBridges.Counting.factorial (0 : ℤ) : ℤ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) hC2; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = 1 := by norm_num
    -- 3.5. restate 3.3
    have s3_5 : 1 * N = 1 := by
      refine (show 1 * N = 1 ↔ N = 1 by simp only [one_mul]).mpr ?_
      simpa only [one_mul] using s3_3
    -- 3.6. calculation
    calc (LeanBridges.Counting.factorial N : ℤ) = (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) s3_3; push_cast at hyp ⊢; exact_mod_cast hyp)
      _ = 1 := by exact Parley.Items.Stdlib.Counting.def_factorial_2
      _ = 1 * N := s3_5.symm
      _ = (LeanBridges.Counting.factorial (N - 1) : ℤ) * N := congrArg (fun t : ℤ => t * N) s3_4.symm

end Parley.Proofs.Setmm.FactorialByPredecessor.FactorialByPredecessor
