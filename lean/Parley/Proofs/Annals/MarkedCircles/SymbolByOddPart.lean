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
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.MarkedCircles.CoprimeFactor
public import Parley.Proofs.Annals.MarkedCircles.SymbolOfPower
public import Parley.Proofs.Annals.MarkedCircles.TurnedOver
public import Parley.Proofs.Annals.MarkedCircles.TwoOverSize

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.SymbolByOddPart

lemma symbol_by_odd_part (a : ℤ) (hH2 : (8 : ℤ) ∣ a - 5) (n : ℤ) (hH3 : 0 < n) (hH4 : a = n ∨ a = -n) (i : ℤ) (hH5 : 0 ≤ i) (w : ℤ) (hH6 : 0 < w) (hH7 : True ∧ ¬ (2 : ℤ) ∣ w) (hH8 : (Int.gcd (2 ^ i.toNat * w) n : ℤ) = 1) :
    jacobiSym (2 ^ i.toNat * w) n.toNat = (-1) ^ i.toNat * jacobiSym a w.toNat := by
  -- 1. lem:coprime-factor, from H8
  have s1 : (Int.gcd w n : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.CoprimeFactor.coprime_factor (x := (2 ^ i.toNat : ℤ)) (y := w) (n := n) hH3 hH8)
  -- 2. lem:two-over-size, from H2, H4
  have s2 : jacobiSym (2 : ℤ) n.toNat = -1 := by exact (Parley.Proofs.Annals.MarkedCircles.TwoOverSize.two_over_size (a := a) hH2 (n := n) hH3 hH4)
  -- 3. lem:symbol-of-power
  have s3 : jacobiSym (2 ^ i.toNat : ℤ) n.toNat = jacobiSym (2 : ℤ) n.toNat ^ i.toNat := by exact (Parley.Proofs.Annals.MarkedCircles.SymbolOfPower.symbol_of_power (a := (2 : ℤ)) (n := n) hH3 (i := i) hH5)
  -- 4. lem:turned-over m := w, from H2, H4, H7, 1
  have s4 : jacobiSym w n.toNat = jacobiSym a w.toNat := by exact (Parley.Proofs.Annals.MarkedCircles.TurnedOver.turned_over (a := a) hH2 (n := n) hH3 hH4 (m := w) hH6 hH7 s1)
  -- 5. calculation
  calc jacobiSym (2 ^ i.toNat * w) n.toNat = jacobiSym (2 ^ i.toNat : ℤ) n.toNat * jacobiSym w n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := (2 ^ i.toNat : ℤ)) (b := w) (n := n) hH3)
    _ = jacobiSym (2 : ℤ) n.toNat ^ i.toNat * jacobiSym w n.toNat := congrArg (fun t : ℤ => t * jacobiSym w n.toNat) s3
    _ = (-1) ^ i.toNat * jacobiSym w n.toNat := congrArg (fun t : ℤ => t ^ i.toNat * jacobiSym w n.toNat) s2
    _ = (-1) ^ i.toNat * jacobiSym a w.toNat := congrArg (fun t : ℤ => (-1) ^ i.toNat * t) s4

end Parley.Proofs.Annals.MarkedCircles.SymbolByOddPart
