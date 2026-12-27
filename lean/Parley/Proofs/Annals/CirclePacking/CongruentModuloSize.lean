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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.CongruentModuloSize

lemma congruent_modulo_size (a : ℤ) (n : ℤ) (hH2 : 0 < n) (hH3 : a = n ∨ a = -n) (x : ℤ) (y : ℤ) (k : ℤ) (hH7 : x - y = a * k) :
    x ≡ y [ZMOD n] := by
  -- 1. cases, from H3
  rcases hH3 with hC1 | hC2
  · skip
    -- 1.1. substitute a = n (C1) into H7
    have s1_1 : x - y = n * k := Eq.subst (motive := (fun t : ℤ => x - y = t * k)) hC1 hH7
    -- 1.2. lem:congruent-by-multiple t := k, from 1.1
    exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := x) (b := y) (n := n) hH2 (t := k) s1_1)
  · skip
    -- 1.3. substitute a = −n (C2) into H7
    have s1_3 : x - y = -n * k := Eq.subst (motive := (fun t : ℤ => x - y = t * k)) hC2 hH7
    -- 1.4. lem:congruent-by-multiple t := −k
    have r96_1 : x - y = n * -k := by linear_combination s1_3
    exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := x) (b := y) (n := n) hH2 (t := -k) r96_1)

end Parley.Proofs.Annals.CirclePacking.CongruentModuloSize
