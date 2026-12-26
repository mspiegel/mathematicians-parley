module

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
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.SizeCoprime

lemma size_coprime (a : ℤ) (n : ℤ) (hH2 : 0 < n) (hH3 : a = n ∨ a = -n) (e : ℤ) (hH5 : (Int.gcd e n : ℤ) = 1) :
    (Int.gcd a e : ℤ) = 1 := by
  -- 1. calculation
  have s1 : (Int.gcd n e : ℤ) = 1 := by
    calc (Int.gcd n e : ℤ) = (Int.gcd e n : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := n) (b := e))
      _ = 1 := hH5
  -- 2. cases, from H3
  rcases hH3 with hC1 | hC2
  · skip
    -- 2.1. substitute a = n (C1) into line 1
    exact Eq.subst (motive := (fun t : ℤ => (Int.gcd t e : ℤ) = 1)) hC1.symm s1
  · skip
    -- 2.2. calculation
    calc (Int.gcd a e : ℤ) = (Int.gcd (-n) e : ℤ) := congrArg (fun t : ℤ => (Int.gcd t e : ℤ)) hC2
      _ = (Int.gcd n e : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_negative (a := n) (b := e))
      _ = 1 := s1

end Parley.Proofs.Annals.MarkedCircles.SizeCoprime
