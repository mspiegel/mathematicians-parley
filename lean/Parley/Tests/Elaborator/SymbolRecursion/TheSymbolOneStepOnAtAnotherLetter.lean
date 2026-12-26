module

public import Functions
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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Tests.Elaborator.SymbolRecursion

/-! Written from tests/elaborator/symbol-recursion.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.SymbolRecursion.TheSymbolOneStepOnAtAnotherLetter

theorem the_symbol_one_step_on_at_another_letter (f : ℝ → ℝ) :
    LeanBridges.Functions.SameFunction (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).1 (fun b : ℝ => (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (0 : ℤ)).1 (b + 1)) (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).2 (Set.univ : Set ℝ) := by
  -- 1. D1
  exact ⟨congrArg Prod.snd (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift_rule_2 f (Set.univ : Set ℝ) (0 : ℤ) (by norm_num)), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift_rule_2 f (Set.univ : Set ℝ) (0 : ℤ) (by norm_num))) t⟩

end Parley.Tests.Elaborator.SymbolRecursion.TheSymbolOneStepOnAtAnotherLetter
