module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/a-row-applying-a-define-on-an-interval.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARowApplyingADefineOnAnInterval.AtTwoArguments

theorem at_two_arguments (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (A : ℝ → ℝ) (hD1 : ∀ x : ℝ, x ∈ (Set.Icc a b : Set ℝ) → A x = f x * f x) (p : ℝ) (hH4 : p ∈ (Set.Icc a b : Set ℝ)) (q : ℝ) (hH5 : q ∈ (Set.Icc a b : Set ℝ)) :
    A p + A q = f p ^ 2 + f q ^ 2 := by
  -- 1. membership, from H3, H4
  -- 2. membership, from H3, H5
  -- 3. calculation
  have r38_3 : p ∈ (Set.Icc a b : Set ℝ) := by exact hH4
  have r38_4 : q ∈ (Set.Icc a b : Set ℝ) := by exact hH5
  calc A p + A q = f p * f p + f q * f q := by simp (disch := omega) only [hD1 _ r38_3, hD1 _ r38_4]
    _ = f p ^ 2 + f q ^ 2 := by ring1

end Parley.Tests.Elaborator.ARowApplyingADefineOnAnInterval.AtTwoArguments
