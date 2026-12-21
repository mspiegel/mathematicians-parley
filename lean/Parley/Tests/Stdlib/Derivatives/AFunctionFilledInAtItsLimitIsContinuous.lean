module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Derivatives.ContinuousExtension

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.AFunctionFilledInAtItsLimitIsContinuous

theorem a_function_filled_in_at_its_limit_is_continuous (V : Set ℝ) (hH1 : V ⊆ (Set.univ : Set ℝ)) (hH2 : V ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ V, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ V)) (t : ℝ) (hH3 : t ∈ V) (p : ℝ) (u : ℝ → ℝ) (hH5 : Set.MapsTo u (V \ ({t} : Set ℝ)) (Set.univ : Set ℝ)) (G : ℝ → ℝ) (hH6 : Set.MapsTo G V (Set.univ : Set ℝ)) (hH7 : ∀ x ∈ V \ ({t} : Set ℝ), G x = u x) (hH8 : G t = p) (hH9 : ∀ c ∈ V \ ({t} : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ V \ ({t} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - L) < ε))) (hH10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) \ ({t} : Set ℝ) ⊆ V \ ({t} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (u x - p) < ε))) :
    (V ⊆ V ∧ (∀ c ∈ V, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ V, abs (x - c) < δ → abs (G x - G c) < ε)))) := by
  -- 1. thm:continuous-extension U := V, c := t, L := p, f := u, F := G, from H1, H2, H3, H5, H6, H7, H8, H9, H10
  exact (Parley.Stdlib.Derivatives.ContinuousExtension.continuous_extension (U := V) hH1 hH2 (c := t) hH3 (L := p) (f := u) (Set.mapsTo_univ _ _) (F := G) (Set.mapsTo_univ _ _) hH7 hH8 hH9 hH10)

end Parley.Tests.Stdlib.Derivatives.AFunctionFilledInAtItsLimitIsContinuous
