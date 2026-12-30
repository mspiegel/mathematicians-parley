module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Trigonometry

/-! Written from tests/stdlib/trigonometry.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Trigonometry.TheSlopeOfTheArctangent

theorem the_slope_of_the_arctangent :
    (∃ a : ℝ → ℝ, Set.MapsTo a (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs ((a x - a 1) / (x - 1) - 1 / 2) < ε)))) := by
  set! a : ℝ → ℝ := fun t : ℝ => Real.arctan t with hD1
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. mun:function-into, from 1
  -- 3. thm:derivative-arctan c := 1, from D1
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs ((a x - a 1) / (x - 1) - 1 / (1 + 1 ^ 2)) < ε)) := by exact (Parley.Items.Stdlib.Trigonometry.thm_derivative_arctan (c := (1 : ℝ)))
  -- 4. substitute 1/(1 + 1²) = 1/2 (arithmetic) into line 3
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs ((a x - a 1) / (x - 1) - 1 / 2) < ε)) := by
    have e_arith : (1 / (1 + 1 ^ 2) : ℚ) = 1 / 2 := by norm_num
    have e_w : (1 / (1 + 1 ^ 2) : ℝ) = 1 / 2 := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) e_arith; push_cast at hyp ⊢; linear_combination hyp
    exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs ((a x - a 1) / (x - 1) - t) < ε)))) e_w s3
  -- 5. exhibit, from 2, 4
  exact ⟨a, Set.mapsTo_univ _ _, s4⟩

end Parley.Tests.Stdlib.Trigonometry.TheSlopeOfTheArctangent
