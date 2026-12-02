module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums
public import Parley.Tests.Elaborator.ADefineReadOverAnotherLetter.TermsOverK

/-! Written from tests/elaborator/a-define-read-over-another-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineReadOverAnotherLetter.ADefineRowOverT

theorem a_define_row_over_t :
    (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = 1 / 2 := by
  -- 1. thm:terms-over-k m := 1
  -- 2. calculation
  calc (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ t ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ LeanBridges.Counting.factorial t : ℚ)) := rfl
    _ = 1 / 2 ^ LeanBridges.Counting.factorial (1 : ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun t : ℤ => (1 / 2 ^ LeanBridges.Counting.factorial t : ℚ))) (a := (1 : ℤ)))
    _ = 1 / 2 := by norm_num

end Parley.Tests.Elaborator.ADefineReadOverAnotherLetter.ADefineRowOverT
