module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.InverseModulo

lemma inverse_modulo (a : ℤ) (n : ℤ) (hH2 : 0 < n) (hH3 : (Int.gcd a n : ℤ) = 1) :
    (∃ u : ℤ, a * u ≡ (1 : ℤ) [ZMOD n]) := by
  -- 1. obtain u, y: thm:bezout
  obtain ⟨u, y, s1⟩ := (Parley.Items.Stdlib.Divisibility.thm_bezout (a := a) (b := n) hH2)
  -- 2. transitivity, from H3, 1
  have s2 : a * u + n * y = 1 := by exact (Eq.trans hH3.symm s1.symm).symm
  -- 3. lem:congruent-by-multiple a := a·u, b := 1, t := −y
  have r1100_1 : a * u - 1 = n * -y := by linear_combination s2
  have s3 : a * u ≡ (1 : ℤ) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := a * u) (b := (1 : ℤ)) (n := n) hH2 (t := -y) r1100_1)
  -- 4. exhibit, from 3
  exact ⟨u, s3⟩

end Parley.Proofs.Annals.MarkedCircles.InverseModulo
