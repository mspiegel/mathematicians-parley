module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.PointGivesRemainder

lemma point_gives_remainder (p : ℤ) (hH1 : 0 < p) (c : ℤ) (y : ℤ) (hH4 : -p < 2 * (c - p * y)) (hH5 : c - p * y < 0) :
    c % p = c - p * y + p ∧ 2 * (c % p) > p := by
  -- 1. inequalities
  have s1 : p < 2 * (c - p * y + p) := by linarith only [hH4]
  -- 2. transitivity, from H1, 1
  have s2 : 0 < 2 * (c - p * y + p) := by exact lt_trans hH1 s1
  -- 3. inequalities
  have s3 : 0 < c - p * y + p := by linarith only [s2]
  -- 4. mun:pos-int-nat, from 3
  have s4 : 0 < c - p * y + p := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := c - p * y + p) s3)
  -- 5. inequalities
  have s5 : c - p * y + p < p := by linarith only [hH5]
  -- 6. algebra
  have s6 : (y - 1) * p + (c - p * y + p) = c := by ring1
  -- 7. mun:mod-remainder r := c − p·y + p, from 4, 5, 6
  have s7 : c % p = c - p * y + p := ((Parley.Items.Stdlib.Divisibility.mun_mod_remainder (a := c) (m := p) hH1 (r := c - p * y + p) (le_of_lt s4) s5)).mpr ⟨y - 1, s6⟩
  -- 8. calculation
  have s8 : 2 * (c % p) > p := by
    calc 2 * (c % p) = 2 * (c - p * y + p) := congrArg (fun t : ℤ => 2 * t) s7
      _ > p := s1
  -- 9. join 7, 8
  have s9a : c % p = c - p * y + p := s7
  have s9b : 2 * (c % p) > p := s8
  exact ⟨s9a, s9b⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.PointGivesRemainder
