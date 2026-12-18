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
public import Parley.Proofs.Hammack.RationalCubeRootOfTwo.OddCube

/-! Written from proofs/hammack/rational-cube-root-of-two.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.RationalCubeRootOfTwo.EvenCube

lemma even_cube (n : ℤ) (hH2 : ∃ k : ℤ, n ^ 3 = 2 * k) :
    (∃ k : ℤ, n = 2 * k) := by
  -- 1. contradiction
  have s1 : ¬ Odd n := by
    intro hS
    -- 1.1. lem:odd-cube, from S
    have s1_1 : Odd (n ^ 3) := by exact (Parley.Proofs.Hammack.RationalCubeRootOfTwo.OddCube.odd_cube (n := n) hS)
    -- 1.2. mun:not-both n := n³, from H2
    have s1_2 : ¬ Odd (n ^ 3) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := n ^ 3) hH2)
    exact s1_2 s1_1
  -- 2. mun:even-or-odd
  have s2 : (∃ k : ℤ, n = 2 * k) ∨ Odd n := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := n))
  -- 3. mun:disjunctive-syllogism P := n is even, Q := n is odd, from 1, 2
  exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism (P := ∃ k : ℤ, n = 2 * k) (Q := Odd n) s2 s1)

end Parley.Proofs.Hammack.RationalCubeRootOfTwo.EvenCube
