module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-count-an-algebra-step-reads.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ACountAnAlgebraStepReads.ACountAnAlgebraStepReads

theorem a_count_an_algebra_step_reads {α : Type*} [Nonempty α] (A : Set α) (n : ℤ) (hH2 : 0 ≤ n) (hH3 : A.encard = ((n.toNat : ℕ) : ℕ∞)) :
    2 * (A.ncard : ℤ) + 1 = 2 * n + 1 := by
  -- 1. algebra, from H3
  (replace hH3 : (A.ncard : ℤ) = n := by rw [Set.ncard_def, hH3, ENat.toNat_coe, Int.toNat_of_nonneg hH2]); (linear_combination (2) * hH3)

end Parley.Tests.Elaborator.ACountAnAlgebraStepReads.ACountAnAlgebraStepReads
