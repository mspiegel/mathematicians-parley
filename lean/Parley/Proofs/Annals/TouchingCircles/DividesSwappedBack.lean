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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.DividesSwappedBack

lemma divides_swapped_back (p : ℤ) (x : ℤ) (y : ℤ) (z : ℤ) (w : ℤ) (hH6 : p ∣ x) (hH7 : p ∣ y) (hH8 : p ∣ z) (hH9 : p ∣ 2 * (x + y + z) - w) :
    p ∣ w := by
  -- 1. mun:divides-sum, from H6, H7
  have s1 : p ∣ x + y := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := x) (b := y) hH6 hH7)
  -- 2. mun:divides-sum, from H8, 1
  have s2 : p ∣ x + y + z := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := x + y) (b := z) s1 hH8)
  -- 3. mun:divides-multiple, from 2
  have s3 : p ∣ (x + y + z) * 2 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := x + y + z) (x := (2 : ℤ)) s2)
  -- 4. mun:divides-difference, from H9, 3
  have s4 : p ∣ (x + y + z) * 2 - (2 * (x + y + z) - w) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := (x + y + z) * 2) (b := 2 * (x + y + z) - w) s3 hH9)
  -- 5. substitute
  have c1 : (x + y + z) * 2 - (2 * (x + y + z) - w) = w := by ring1
  have row1 : p ∣ w := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s4
  exact row1

end Parley.Proofs.Annals.TouchingCircles.DividesSwappedBack
