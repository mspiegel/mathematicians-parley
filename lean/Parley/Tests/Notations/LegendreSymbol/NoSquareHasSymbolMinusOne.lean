module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning

/-! Written from tests/notations/legendre-symbol.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.LegendreSymbol.NoSquareHasSymbolMinusOne

theorem no_square_has_symbol_minus_one (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (hH3 : p ≠ 2) (a : ℤ) (hH5 : ¬ p ∣ a) (hH6 : ¬ (∃ b : ℤ, b ^ 2 ≡ a [ZMOD p])) :
    jacobiSym a p.toNat = -1 := by
  -- 1. mun:legendre-symbol-sign, from H2, H5
  have s1 : jacobiSym a p.toNat = 1 ∨ jacobiSym a p.toNat = -1 := by exact (Parley.Items.Stdlib.Divisibility.mun_legendre_symbol_sign (p := p) hH1 hH2 (a := a) hH5)
  -- 2. contradiction
  have s2 : jacobiSym a p.toNat ≠ 1 := by
    intro hS1
    -- 2.1. def:legendre-symbol, from H2, H3, H5, S1
    have s2_1 : ∃ b : ℤ, b ^ 2 ≡ a [ZMOD p] := by exact ((Parley.Items.Stdlib.Divisibility.def_legendre_symbol (p := p) hH1 hH2 hH3 (a := a) hH5)).mp hS1
    exact hH6 s2_1
  -- 3. mun:disjunctive-syllogism-left, from 1, 2
  exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := jacobiSym a p.toNat = 1) (Q := jacobiSym a p.toNat = -1) s1 s2)

end Parley.Tests.Notations.LegendreSymbol.NoSquareHasSymbolMinusOne
