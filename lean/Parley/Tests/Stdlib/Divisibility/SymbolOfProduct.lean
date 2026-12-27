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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from tests/stdlib/divisibility.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Divisibility.SymbolOfProduct

theorem symbol_of_product (a : ℤ) (m : ℤ) (hH2 : 0 < m) (n : ℤ) (hH3 : 0 < n) :
    jacobiSym a (m * n).toNat = jacobiSym a m.toNat * jacobiSym a n.toNat := by
  -- 1. thm:divisibility-symbol-of-product
  exact (Parley.Items.Stdlib.Divisibility.thm_symbol_of_product (a := a) (m := m) hH2 (n := n) hH3)

end Parley.Tests.Stdlib.Divisibility.SymbolOfProduct
