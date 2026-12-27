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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.OddAboveOne

lemma odd_above_one (n : ℤ) (hH1 : 0 < n) (hH2 : n > 1) (h : ℤ) (hH3 : 0 ≤ h) (hH4 : n = 2 * h + 1) :
    0 < h := by
  -- 1. substitute n = 2·h + 1 (H4) into H2
  have s1 : 2 * h + 1 > 1 := Eq.subst (motive := (fun t : ℤ => t > 1)) hH4 hH2
  -- 2. inequalities
  have s2 : 0 < h := by linarith only [s1]
  -- 3. mun:pos-int-nat, from 2
  exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := h) s2)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.OddAboveOne
