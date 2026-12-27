module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.DividesSize

lemma divides_size (a : ℤ) (n : ℤ) (hH2 : 0 < n) (hH3 : a = n ∨ a = -n) (p : ℤ) (hH5 : p ∣ n) :
    p ∣ a := by
  -- 1. cases, from H3
  rcases hH3 with hC1 | hC2
  · skip
    -- 1.1. substitute a = n (C1) into H5
    exact Eq.subst (motive := (fun t : ℤ => p ∣ t)) hC1.symm hH5
  · skip
    -- 1.2. mun:divides-multiple, from H5
    have s1_2 : p ∣ n * -1 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := n) (x := (-1 : ℤ)) hH5)
    -- 1.3. substitute
    have c1 : n * -1 = a := by linear_combination (-1) * hC2
    have row1 : p ∣ a := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s1_2
    exact row1

end Parley.Proofs.Annals.CirclePacking.DividesSize
