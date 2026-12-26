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
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.DividesNeighbour

lemma divides_neighbour (p : ℤ) (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH6 : p ∣ a) (hH7 : p ∣ b) (hH8 : p ∣ c) (hH9 : p ∣ d) (i : ℤ) :
    p ∣ (a + c) * i ^ 2 - (a + c + b - d) * i + b := by
  -- 1. mun:divides-sum, from H6, H8
  have s1 : p ∣ a + c := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := a) (b := c) hH6 hH8)
  -- 2. mun:divides-sum, from H7, 1
  have s2 : p ∣ a + c + b := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := a + c) (b := b) s1 hH7)
  -- 3. mun:divides-difference, from H9, 2
  have s3 : p ∣ a + c + b - d := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := a + c + b) (b := d) s2 hH9)
  -- 4. mun:divides-multiple, from 1
  have s4 : p ∣ (a + c) * i ^ 2 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := a + c) (x := i ^ 2) s1)
  -- 5. mun:divides-multiple, from 3
  have s5 : p ∣ (a + c + b - d) * i := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := a + c + b - d) (x := i) s3)
  -- 6. mun:divides-difference, from 4, 5
  have s6 : p ∣ (a + c) * i ^ 2 - (a + c + b - d) * i := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := (a + c) * i ^ 2) (b := (a + c + b - d) * i) s4 s5)
  -- 7. mun:divides-sum, from H7, 6
  exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := (a + c) * i ^ 2 - (a + c + b - d) * i) (b := b) s6 hH7)

end Parley.Proofs.Annals.TouchingCircles.DividesNeighbour
