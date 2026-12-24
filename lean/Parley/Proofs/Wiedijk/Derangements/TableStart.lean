module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.TableStart

lemma table_start (m : ℤ) (hH1 : 0 ≤ m) (T : ℤ → ℤ → ℤ) (hD1 : ∀ b : ℤ, 0 ≤ b → (∀ m : ℤ, 0 ≤ m → T b m = (∑ j ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℤ) * (LeanBridges.Counting.factorial (m + (b - j)) : ℤ) : ℤ)))) :
    T 0 m = (LeanBridges.Counting.factorial m : ℤ) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. mun:binomial-zero-index
  have s2 : (LeanBridges.Counting.choose (0 : ℤ) (0 : ℤ) : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_binomial_zero_index (n := (0 : ℤ)) (by norm_num))
  -- 3. calculation
  calc T 0 m = (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat * (LeanBridges.Counting.choose (0 : ℤ) j : ℤ) * (LeanBridges.Counting.factorial (m + (0 - j)) : ℤ) : ℤ)) := by simp (disch := omega) only [hD1]
    _ = (-1) ^ 0 * (LeanBridges.Counting.choose (0 : ℤ) (0 : ℤ) : ℤ) * (LeanBridges.Counting.factorial (m + (0 - 0)) : ℤ) := by
        refine (show (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat * (LeanBridges.Counting.choose (0 : ℤ) j : ℤ) * (LeanBridges.Counting.factorial (m + (0 - j)) : ℤ) : ℤ)) = (-1) ^ 0 * (LeanBridges.Counting.choose (0 : ℤ) (0 : ℤ) : ℤ) * (LeanBridges.Counting.factorial (m + (0 - 0)) : ℤ) ↔ (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ j.toNat * (LeanBridges.Counting.choose (0 : ℤ) j : ℤ) * (LeanBridges.Counting.factorial (m + (0 - j)) : ℤ) : ℤ)) = (-1) ^ 0 * (LeanBridges.Counting.choose (0 : ℤ) (0 : ℤ) : ℤ) * (LeanBridges.Counting.factorial m : ℤ) by simp only [sub_zero, add_zero]).mpr ?_
        have hI : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((-1) ^ k.toNat * (LeanBridges.Counting.choose (0 : ℤ) k : ℤ) * (LeanBridges.Counting.factorial (m + (0 - k)) : ℤ) : ℤ)) = (-1) ^ 0 * (LeanBridges.Counting.choose (0 : ℤ) (0 : ℤ) : ℤ) * (LeanBridges.Counting.factorial (m + (0 - 0)) : ℤ) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun j : ℤ => (-1) ^ j.toNat * (LeanBridges.Counting.choose (0 : ℤ) j : ℤ) * (LeanBridges.Counting.factorial (m + (0 - j)) : ℤ))) (a := (0 : ℤ))))
        simpa only [sub_zero, add_zero, Int.cast_zero] using hI
    _ = (-1) ^ 0 * 1 * (LeanBridges.Counting.factorial (m + (0 - 0)) : ℤ) := congrArg (fun t : ℤ => (-1) ^ 0 * t * (LeanBridges.Counting.factorial (m + (0 - 0)) : ℤ)) s2
    _ = (LeanBridges.Counting.factorial m : ℤ) := by
        refine (show (-1) ^ 0 * 1 * (LeanBridges.Counting.factorial (m + (0 - 0)) : ℤ) = (LeanBridges.Counting.factorial m : ℤ) ↔ (-1) ^ 0 * (LeanBridges.Counting.factorial m : ℤ) = (LeanBridges.Counting.factorial m : ℤ) by simp only [mul_one, sub_zero, add_zero]).mpr ?_
        ring1

end Parley.Proofs.Wiedijk.Derangements.TableStart
