module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Divisibility

/-! Written from tests/notations/legendre-symbol.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.LegendreSymbol.TheSymbolBesideOtherBars

theorem the_symbol_beside_other_bars {α : Type*} [Nonempty α] (X : Set α) (a : ℤ) (n : ℤ) (x : ℝ) (hH5 : X.Finite) (hH6 : abs (jacobiSym a n.toNat : ℝ) * abs x = (X.ncard : ℝ)) :
    (X.ncard : ℝ) = abs x * abs (jacobiSym a n.toNat : ℝ) := by
  -- 1. mun:legendre-symbol-integer
  -- 2. membership, from 1
  -- 3. calculation
  calc (X.ncard : ℝ) = abs (jacobiSym a n.toNat : ℝ) * abs x := hH6.symm
    _ = abs x * abs (jacobiSym a n.toNat : ℝ) := by ring1

end Parley.Tests.Notations.LegendreSymbol.TheSymbolBesideOtherBars
