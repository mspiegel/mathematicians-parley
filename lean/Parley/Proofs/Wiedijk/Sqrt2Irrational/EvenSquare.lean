module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning
public import Parley.Proofs.Wiedijk.Sqrt2Irrational.OddSquare

/-! Written from proofs/wiedijk/sqrt2-irrational.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Sqrt2Irrational.EvenSquare

lemma even_square (n : ℤ) (hH2 : ∃ k : ℤ, n ^ 2 = 2 * k) :
    (∃ k : ℤ, n = 2 * k) := by
  -- 1. contradiction
  have s1 : ¬ Odd n := by
    intro hS
    -- 1.1. lem:odd-square, from S
    have s1_1 : Odd (n ^ 2) := by exact (Parley.Proofs.Wiedijk.Sqrt2Irrational.OddSquare.odd_square (n := n) hS)
    -- 1.2. mun:not-both n := n², from H2
    have s1_2 : ¬ Odd (n ^ 2) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := n ^ 2) hH2)
    exact s1_2 s1_1
  -- 2. mun:even-or-odd
  have s2 : (∃ k : ℤ, n = 2 * k) ∨ Odd n := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := n))
  -- 3. mun:disjunctive-syllogism P := n is even, Q := n is odd, from 1, 2
  exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism (P := ∃ k : ℤ, n = 2 * k) (Q := Odd n) s2 s1)

end Parley.Proofs.Wiedijk.Sqrt2Irrational.EvenSquare
