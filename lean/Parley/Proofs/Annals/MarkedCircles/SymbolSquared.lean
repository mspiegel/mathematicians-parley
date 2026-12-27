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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.SymbolSquared

lemma symbol_squared (a : ℤ) (n : ℤ) (hH2 : 0 < n) (hH3 : (Int.gcd a n : ℤ) = 1) :
    jacobiSym a n.toNat * jacobiSym a n.toNat = 1 := by
  -- 1. algebra
  have s1 : a * a = a ^ 2 := by ring1
  -- 2. calculation
  calc jacobiSym a n.toNat * jacobiSym a n.toNat = jacobiSym (a * a) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := a) (b := a) (n := n) hH2).symm
    _ = jacobiSym (a ^ 2) n.toNat := congrArg (fun t : ℤ => jacobiSym t n.toNat) s1
    _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_of_square (a := a) (n := n) hH2 hH3)

end Parley.Proofs.Annals.MarkedCircles.SymbolSquared
