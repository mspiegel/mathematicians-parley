module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.PositiveSide

lemma positive_side (a : ℤ) (b : ℤ) (hH3 : a + b > 0) (hH4 : a * b > 0) (n : ℤ) (hH5 : 0 < n) (hH6 : a = n ∨ a = -n) :
    a = n := by
  -- 1. mun:square-nonneg
  have s1 : a ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := a))
  -- 2. inequalities, from H4, 1
  have s2 : a ^ 2 + a * b > 0 := by linarith only [hH4, s1]
  -- 3. substitute
  have s3 : (a + b) * a > 0 := by
    have c1 : a ^ 2 + a * b = (a + b) * a := by ring1
    have row1 : (a + b) * a > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) c1 s2
    exact row1
  -- 4. inequalities
  have s4 : a + b ≥ 0 := by linarith only [hH3]
  -- 5. mun:factor-positive a := a + b, b := a, from 3, 4
  have s5 : a > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_factor_positive (a := a + b) (b := a) s4 s3)
  -- 6. contradiction
  have s6 : a ≠ -n := by
    intro hS
    -- 6.1. substitute a = −n (S) into line 5
    have s6_1 : -n > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) hS s5
    -- 6.2. inequalities, from H5
    have s6_2 : ¬ -n > 0 := by linarith only [hH5]
    exact s6_2 s6_1
  -- 7. mun:disjunctive-syllogism, from H6, 6
  exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism (P := a = n) (Q := a = -n) hH6 s6)

end Parley.Proofs.Annals.MarkedCircles.PositiveSide
