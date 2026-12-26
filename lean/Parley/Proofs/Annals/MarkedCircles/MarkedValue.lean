module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF
public import Parley.Items.Proofs.Annals.MarkedCircles
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.MarkedCircles.CoprimeFactor
public import Parley.Proofs.Annals.MarkedCircles.ValueAsSquare
public import Parley.Proofs.Hammack.CongruentSameGcd.CongruentSameGcd

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.MarkedValue

theorem marked_value (n : ℤ) (hH1 : 0 < n) (hH2 : True ∧ ¬ (2 : ℤ) ∣ n) (b : ℤ) (c : ℤ) (d : ℤ) (hH6 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])) (x : ℤ) (e : ℤ) (hH9 : e ≡ b * x ^ 2 - (b + c - d) * x + c [ZMOD n]) (hH10 : (Int.gcd e n : ℤ) = 1) :
    jacobiSym e n.toNat = -1 := by
  -- 1. D1, from H6
  have s1 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]) := hH6
  -- 2. obtain v from line 1
  obtain ⟨v, ⟨s2a, s2b⟩⟩ := s1
  -- 3. obtain s, t from line 2
  obtain ⟨s, t, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2b
  -- 4. lem:value-as-square, from 3
  have s4 : b * x ^ 2 - (b + c - d) * x + c ≡ v * (s * x + t) ^ 2 [ZMOD n] := by exact (Parley.Proofs.Annals.MarkedCircles.ValueAsSquare.value_as_square (n := n) hH1 (b := b) (c := c) (d := d) (v := v) (s := s) (t := t) s3a s3b s3c (x := x))
  -- 5. calculation
  have s5 : e ≡ v * (s * x + t) ^ 2 [ZMOD n] := by
    calc e ≡ b * x ^ 2 - (b + c - d) * x + c [ZMOD n] := hH9
      _ ≡ v * (s * x + t) ^ 2 [ZMOD n] := s4
  -- 6. calculation
  have s6 : (Int.gcd (v * (s * x + t) * (s * x + t)) n : ℤ) = 1 := by
    calc (Int.gcd (v * (s * x + t) * (s * x + t)) n : ℤ) = (Int.gcd (v * (s * x + t) ^ 2) n : ℤ) := by rw [show (Int.gcd (v * (s * x + t) * (s * x + t)) n : ℤ) = (Int.gcd (v * (s * x + t) ^ 2) n : ℤ) by ring_nf]
      _ = (Int.gcd e n : ℤ) := by exact (Parley.Proofs.Hammack.CongruentSameGcd.CongruentSameGcd.congruent_same_gcd (a := v * (s * x + t) ^ 2) (b := e) (n := n) hH1 s5.symm)
      _ = 1 := hH10
  -- 7. lem:coprime-factor x := v·(s·x + t), y := s·x + t, from 6
  have s7 : (Int.gcd (s * x + t) n : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.CoprimeFactor.coprime_factor (x := v * (s * x + t)) (y := s * x + t) (n := n) hH1 s6)
  -- 8. thm:symbol-of-square, from 7
  have s8 : jacobiSym ((s * x + t) ^ 2) n.toNat = 1 := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_of_square (a := s * x + t) (n := n) hH1 s7)
  -- 9. calculation
  calc jacobiSym e n.toNat = jacobiSym (v * (s * x + t) ^ 2) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_congruent (a := e) (b := v * (s * x + t) ^ 2) (n := n) hH1 hH2 s5)
    _ = jacobiSym v n.toNat * jacobiSym ((s * x + t) ^ 2) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := v) (b := (s * x + t) ^ 2) (n := n) hH1)
    _ = -1 * jacobiSym ((s * x + t) ^ 2) n.toNat := congrArg (fun u : ℤ => u * jacobiSym ((s * x + t) ^ 2) n.toNat) s2a
    _ = -1 * 1 := congrArg (fun u : ℤ => -1 * u) s8
    _ = -1 := by norm_num

end Parley.Proofs.Annals.MarkedCircles.MarkedValue
