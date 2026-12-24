module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Parley.Stdlib.Exponential.DerivativeExp

/-! Written from tests/stdlib/exponential.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Exponential.ExpOnAnInterval

theorem exp_on_an_interval (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH2 : Set.MapsTo g D (Set.univ : Set ℝ)) (hH3 : (Set.Ioo (-2 - 1 : ℝ) (-2 + 1 : ℝ) : Set ℝ) ⊆ D) (hH4 : ∀ y ∈ D, g y = Real.exp y) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (-2 - δ) (-2 + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - -2) ∧ abs (x - -2) < δ → abs ((g x - g (-2)) / (x - -2) - Real.exp (-2 : ℝ)) < ε))) := by
  -- 1. thm:derivative-exp c := −2, r := 1, from H1, H2, H3, H4
  exact (Parley.Stdlib.Exponential.DerivativeExp.derivative_exp (D := D) hH1 (h := g) (Set.mapsTo_univ _ _) (c := (-2 : ℝ)) (r := (1 : ℝ)) (by norm_num) hH3 hH4)

end Parley.Tests.Stdlib.Exponential.ExpOnAnInterval
