module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Tests.Elaborator.SumLetterAtASymbolRecursion

/-! Written from tests/elaborator/sum-letter-at-a-symbol-recursion.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.SumLetterAtASymbolRecursion.ThePowersMapByItsDefinition

theorem the_powers_map_by_its_definition (f : ℝ → ℝ) (n : ℤ) (hH2 : 0 ≤ n) (c : ℝ) :
    (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (f c * x ^ k.toNat : ℝ)) = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (f c * x ^ k.toNat : ℝ)) := by
  -- 1. D3
  exact rfl

end Parley.Tests.Elaborator.SumLetterAtASymbolRecursion.ThePowersMapByItsDefinition
