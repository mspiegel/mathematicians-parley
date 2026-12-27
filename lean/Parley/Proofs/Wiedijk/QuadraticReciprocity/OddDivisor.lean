module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.OddDivisor

lemma odd_divisor (N : ℤ) (hH1 : 0 < N) (hH2 : True ∧ ¬ (2 : ℤ) ∣ N) (d : ℤ) (hH3 : 0 < d) (hH4 : d ∣ N) :
    (True ∧ ¬ (2 : ℤ) ∣ d) := by
  -- 1. def:odd, from H2
  have s1 : ¬ (2 : ℤ) ∣ N := hH2.2
  -- 2. contradiction
  have s2 : ¬ (2 : ℤ) ∣ d := by
    intro hS
    -- 2.1. mun:divides-transitive, from H4, S
    have s2_1 : (2 : ℤ) ∣ N := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := (2 : ℤ)) (e := d) (n := N) hS hH4)
    exact s1 s2_1
  -- 3. def:odd, from 2
  exact ⟨by trivial, s2⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.OddDivisor
