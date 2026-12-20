module

public import Functions
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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

namespace Parley.Tests.Elaborator.SymbolRecursion.TheSymbolAtAPoint

theorem the_symbol_at_a_point (f : ℝ → ℝ) :
    (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).1 0 = f 1 := by
  -- 1. D1
  have s1 : LeanBridges.Functions.SameFunction (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).1 (fun x : ℝ => (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (0 : ℤ)).1 (x + 1)) (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).2 (Set.univ : Set ℝ) := by exact ⟨congrArg Prod.snd (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift_rule_2 f (Set.univ : Set ℝ) (0 : ℤ) (by norm_num)), fun pt _ => congrFun (congrArg Prod.fst (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift_rule_2 f (Set.univ : Set ℝ) (0 : ℤ) (by norm_num))) pt⟩
  -- 2. D1
  have s2 : LeanBridges.Functions.SameFunction (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (0 : ℤ)).1 f (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (0 : ℤ)).2 (Set.univ : Set ℝ) := by exact ⟨congrArg Prod.snd (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift_rule_1 f (Set.univ : Set ℝ)), fun pt _ => congrFun (congrArg Prod.fst (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift_rule_1 f (Set.univ : Set ℝ))) pt⟩
  -- 3. substitute line 1
  have s3 : (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).1 0 = (fun x : ℝ => (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (0 : ℤ)).1 (x + 1)) 0 := congrArg (fun t : ℝ → ℝ => t 0) (funext (fun pt => (s1).2 ((s1).1.symm.subset (Set.mem_univ pt))))
  -- 4. restate 3
  have s4 : (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).1 0 = (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (0 : ℤ)).1 (0 + 1) := by
    refine (show (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).1 0 = (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (0 : ℤ)).1 (0 + 1) ↔ (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).1 0 = (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (0 : ℤ)).1 1 by simp only [zero_add]).mpr ?_
    simpa only [zero_add, Int.cast_one, Int.cast_zero] using s3
  -- 5. calculation
  calc (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (1 : ℤ)).1 0 = (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f (Set.univ : Set ℝ) (0 : ℤ)).1 (0 + 1) := s4
    _ = f (0 + 1) := congrArg (fun t : ℝ → ℝ => t (0 + 1)) (funext (fun pt => (s2).2 ((s2).1.symm.subset (Set.mem_univ pt))))
    _ = f 1 := by norm_num

end Parley.Tests.Elaborator.SymbolRecursion.TheSymbolAtAPoint
