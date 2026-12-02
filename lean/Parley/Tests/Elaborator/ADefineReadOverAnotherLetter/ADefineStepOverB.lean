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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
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

namespace Parley.Tests.Elaborator.ADefineReadOverAnotherLetter.ADefineStepOverB

theorem a_define_step_over_b (m : ℤ) (hH1 : 0 < m) :
    True := by
  -- 1. D0, from H1
  have s1 : (∑ k ∈ Finset.Icc (1 : ℤ) m, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ b ∈ Finset.Icc (1 : ℤ) m, (1 / 2 ^ LeanBridges.Counting.factorial b : ℚ)) := rfl
  -- 2. thm:terms-over-k
  -- 3. mun:sum-real a := 1, b := m, from 2
  -- 4. substitute Σ(b = 1 to m) 1/2^(b!) = s(m) (line 1) into line 3
  exact trivial

end Parley.Tests.Elaborator.ADefineReadOverAnotherLetter.ADefineStepOverB
