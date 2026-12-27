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

/-! Written from tests/elaborator/a-definition-met-turned-round.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefinitionMetTurnedRound.ADefinitionUnfoldedFromALineTurnedRound

theorem a_definition_unfolded_from_a_line_turned_round (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (hH3 : p ≠ 2) (a : ℤ) (hH5 : ¬ p ∣ a) (hH6 : 1 = jacobiSym a p.toNat) :
    (∃ b : ℤ, b ^ 2 ≡ a [ZMOD p]) := by
  -- 1. def:legendre-symbol, from H2, H3, H5, H6
  exact ((Parley.Items.Stdlib.Divisibility.def_legendre_symbol (p := p) hH1 hH2 hH3 (a := a) hH5)).mp hH6.symm

end Parley.Tests.Elaborator.ADefinitionMetTurnedRound.ADefinitionUnfoldedFromALineTurnedRound
