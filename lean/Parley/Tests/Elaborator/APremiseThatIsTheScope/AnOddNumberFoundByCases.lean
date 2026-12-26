module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning

/-! Written from tests/elaborator/a-premise-that-is-the-scope.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APremiseThatIsTheScope.AnOddNumberFoundByCases

theorem an_odd_number_found_by_cases (N : ℤ) (hH2 : ¬ (2 : ℤ) ∣ N) :
    (∃ k : ℤ, N = 2 * k + 1) := by
  -- 1. mun:even-or-odd
  have s1 : (2 : ℤ) ∣ N ∨ True ∧ ¬ (2 : ℤ) ∣ N := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := N))
  -- 2. mun:disjunctive-syllogism-left P := N is even, Q := N is odd, from H2, 1
  have s2 : True ∧ ¬ (2 : ℤ) ∣ N := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := (2 : ℤ) ∣ N) (Q := True ∧ ¬ (2 : ℤ) ∣ N) s1 hH2)
  -- 3. mun:odd-form, from 2
  exact ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := N))).mp s2

end Parley.Tests.Elaborator.APremiseThatIsTheScope.AnOddNumberFoundByCases
