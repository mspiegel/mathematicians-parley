module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/an-instantiation-beside-a-subset.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnInstantiationBesideASubset.AnInstantiationBesideASubset

theorem an_instantiation_beside_a_subset (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (a : ℝ) (q : ℝ) (y : ℝ) (hH6a : (Set.Ioo (a - q) (a + q) : Set ℝ) \ ({a} : Set ℝ) ⊆ D) (hH6b : ∀ x : ℝ, 0 < abs (x - a) ∧ abs (x - a) < q → abs (f x - a) < 1) (hH7 : 0 < abs (y - a) ∧ abs (y - a) < q) :
    abs (f y - a) < 1 := by
  -- 1. instantiate x := y in H6, from H7
  exact (hH6b y hH7)

end Parley.Tests.Elaborator.AnInstantiationBesideASubset.AnInstantiationBesideASubset
