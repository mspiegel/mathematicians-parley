module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder

/-! Written from tests/elaborator/a-symbol-recursion-over-a-set-builder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASymbolRecursionOverASetBuilder.ASymbolRecursionOverASetBuilder

theorem a_symbol_recursion_over_a_set_builder (f : ℝ → ℝ) (k : ℤ) (hH2 : 0 ≤ k) :
    LeanBridges.Functions.SameFunction (fun c : ℝ => (Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder.repeatedLift f (Set.univ : Set ℝ) k).1 c + 1) (Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder.repeatedLift f (Set.univ : Set ℝ) (k + 1)).1 {c : ℝ | c > 0} (Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder.repeatedLift f (Set.univ : Set ℝ) (k + 1)).2 := by
  -- 1. D2
  exact ⟨(congrArg Prod.snd (Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder.repeatedLift_rule_2 f (Set.univ : Set ℝ) k hH2)).symm, fun t _ => (congrFun (congrArg Prod.fst (Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder.repeatedLift_rule_2 f (Set.univ : Set ℝ) k hH2)) t).symm⟩

end Parley.Tests.Elaborator.ASymbolRecursionOverASetBuilder.ASymbolRecursionOverASetBuilder
