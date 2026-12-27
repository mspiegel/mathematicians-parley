module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from tests/stdlib/divisibility.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Divisibility.SymbolCongruent

theorem symbol_congruent (a : ℤ) (b : ℤ) (n : ℤ) (hH3 : 0 < n) (hH4 : True ∧ ¬ (2 : ℤ) ∣ n) (hH5 : a ≡ b [ZMOD n]) :
    jacobiSym a n.toNat = jacobiSym b n.toNat := by
  -- 1. thm:divisibility-symbol-congruent, from H4, H5
  exact (Parley.Items.Stdlib.Divisibility.thm_symbol_congruent (a := a) (b := b) (n := n) hH3 hH4 hH5)

end Parley.Tests.Stdlib.Divisibility.SymbolCongruent
