module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Sets

/-! Written from tests/notations/sets.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Sets.OddNotInTheEvens

theorem odd_not_in_the_evens :
    ¬ (3 : ℤ) ∈ {x : ℤ | 0 < x ∧ (∃ k : ℤ, x = 2 * k)} := by
  set E : Set ℤ := {x : ℤ | 0 < x ∧ (∃ k : ℤ, x = 2 * k)} with hD1
  -- 1. arithmetic
  have s1 : Odd (3 : ℤ) := by norm_num
  -- 2. mun:odd-not-even n := 3, from 1
  have s2 : ¬ (∃ k : ℤ, 3 = 2 * k) := by exact (Parley.Items.Stdlib.Divisibility.mun_odd_not_even (n := (3 : ℤ)) s1)
  -- 3. contradiction
  intro hS
  -- 3.1. def:set-builder u := 3, from D1, S
  have s3_1 : ∃ k : ℤ, 3 = 2 * k := (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun x : ℤ => ∃ k : ℤ, x = 2 * k)) (X := {n : ℤ | 0 < n}) (u := (3 : ℤ)))).mp hS).2
  exact s2 s3_1

end Parley.Tests.Notations.Sets.OddNotInTheEvens
