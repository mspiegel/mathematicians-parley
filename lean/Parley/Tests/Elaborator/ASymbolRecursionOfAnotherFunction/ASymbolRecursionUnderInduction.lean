module

public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives

/-! Written from tests/elaborator/a-symbol-recursion-of-another-function.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASymbolRecursionOfAnotherFunction.ASymbolRecursionUnderInduction

theorem a_symbol_recursion_under_induction (f : ℝ → ℝ) (k : ℤ) (hH2 : 0 ≤ k) :
    LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (k + 1)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (k + 1)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 c) / (x - c) - L) < ε))} := by
  -- 1. induction on m starting at 0
  have s1 : ∀ m : ℤ, 0 ≤ m → LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (m + 1)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) m).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (m + 1)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) m).1 c) / (x - c) - L) < ε))} := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. def:nth-derivative
      exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f (Set.univ : Set ℝ) (0 : ℤ) (by norm_num)), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f (Set.univ : Set ℝ) (0 : ℤ) (by norm_num))) t⟩
    | succ m hK1 hK2 =>
      -- 1.2. def:nth-derivative
      exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f (Set.univ : Set ℝ) (m + 1) (add_nonneg (hK1) (by norm_num))), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f (Set.univ : Set ℝ) (m + 1) (add_nonneg (hK1) (by norm_num)))) t⟩
  -- 2. instantiate m := k in line 1
  exact (s1 k hH2)

end Parley.Tests.Elaborator.ASymbolRecursionOfAnotherFunction.ASymbolRecursionUnderInduction
