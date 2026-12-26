module

public import Batteries.Tactic.Init
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.AtMostHalf

lemma at_most_half (h : ℤ) (m : ℤ) (hH3 : 2 * m ≤ 2 * h + 1) :
    m ≤ h := by
  -- the theorem. contradiction
  by_contra hS
  -- 1. inequalities, from S
  have s1 : h < m := by linarith only [hS]
  -- 2. mun:integer-step m := h, n := m, from 1
  have s2 : h + 1 ≤ m := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := h) (n := m) s1)
  -- 3. inequalities
  have s3 : 2 * (h + 1) ≤ 2 * m := by linarith only [s2]
  -- 4. inequalities, from 3
  have s4 : ¬ 2 * m ≤ 2 * h + 1 := by linarith only [s3]
  exact s4 hH3

end Parley.Proofs.Wiedijk.QuadraticReciprocity.AtMostHalf
