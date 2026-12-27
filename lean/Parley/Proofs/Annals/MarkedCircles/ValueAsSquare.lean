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
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.ValueAsSquare

lemma value_as_square (n : ℤ) (hH1 : 0 < n) (b : ℤ) (c : ℤ) (d : ℤ) (v : ℤ) (s : ℤ) (t : ℤ) (hH8 : b ≡ v * s ^ 2 [ZMOD n]) (hH9 : c ≡ v * t ^ 2 [ZMOD n]) (hH10 : d ≡ v * (s + t) ^ 2 [ZMOD n]) (x : ℤ) :
    b * x ^ 2 - (b + c - d) * x + c ≡ v * (s * x + t) ^ 2 [ZMOD n] := by
  -- 1. obtain i: lem:multiple-of-congruent, from H8
  obtain ⟨i, s1⟩ := (Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent.multiple_of_congruent (a := b) (b := v * s ^ 2) (n := n) hH1 hH8)
  -- 2. obtain j: lem:multiple-of-congruent, from H9
  obtain ⟨j, s2⟩ := (Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent.multiple_of_congruent (a := c) (b := v * t ^ 2) (n := n) hH1 hH9)
  -- 3. obtain k: lem:multiple-of-congruent, from H10
  obtain ⟨k, s3⟩ := (Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent.multiple_of_congruent (a := d) (b := v * (s + t) ^ 2) (n := n) hH1 hH10)
  -- 4. calculation
  have s4 : b * x ^ 2 - (b + c - d) * x + c - v * (s * x + t) ^ 2 = n * (i * x ^ 2 - (i + j - k) * x + j) := by
    calc b * x ^ 2 - (b + c - d) * x + c - v * (s * x + t) ^ 2 = (b - v * s ^ 2) * x ^ 2 - (b - v * s ^ 2 + (c - v * t ^ 2) - (d - v * (s + t) ^ 2)) * x + (c - v * t ^ 2) := by ring1
      _ = n * i * x ^ 2 - (n * i + (c - v * t ^ 2) - (d - v * (s + t) ^ 2)) * x + (c - v * t ^ 2) := congrArg (fun u : ℤ => u * x ^ 2 - (u + (c - v * t ^ 2) - (d - v * (s + t) ^ 2)) * x + (c - v * t ^ 2)) s1
      _ = n * i * x ^ 2 - (n * i + n * j - (d - v * (s + t) ^ 2)) * x + n * j := congrArg (fun u : ℤ => n * i * x ^ 2 - (n * i + u - (d - v * (s + t) ^ 2)) * x + u) s2
      _ = n * i * x ^ 2 - (n * i + n * j - n * k) * x + n * j := congrArg (fun u : ℤ => n * i * x ^ 2 - (n * i + n * j - u) * x + n * j) s3
      _ = n * (i * x ^ 2 - (i + j - k) * x + j) := by ring1
  -- 5. lem:congruent-by-multiple a := b·x² − (b + c − d)·x + c, b := v·(s·x + t)², t := i·x² − (i + j − k)·x + j, from 4
  exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := b * x ^ 2 - (b + c - d) * x + c) (b := v * (s * x + t) ^ 2) (n := n) hH1 (t := i * x ^ 2 - (i + j - k) * x + j) s4)

end Parley.Proofs.Annals.MarkedCircles.ValueAsSquare
