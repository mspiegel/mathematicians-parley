module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativePower

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.ASquareIsDifferentiable

theorem a_square_is_differentiable (g : ℝ → ℝ) (hH2 : ∀ x : ℝ, g x = x ^ 2) :
    (∀ c ∈ (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))) := by
  -- 1. proof
  have s1 : ∀ c ∈ (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := by
    intro c hK1
    -- 1.1. thm:derivative-power D := ℝ, h := g, n := 2, r := 1, from H2
    have r241_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
    have r241_2 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := c - 1) (b := c + 1))
    have s1_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - 2 * c ^ ((2 - 1) : ℤ).toNat) < ε)) := by intro ε h_2; exact_mod_cast (Parley.Stdlib.Derivatives.DerivativePower.derivative_power (D := (Set.univ : Set ℝ)) r241_1 (h := g) (Set.mapsTo_univ _ _) (n := (2 : ℤ)) (by norm_num) (c := c) (r := (1 : ℝ)) (by norm_num) r241_2 (by simpa only [Set.mem_univ, forall_const, Int.reduceToNat] using hH2)) ε h_2
    -- 1.2. exhibit, from 1.1
    have s1_2 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := ⟨2 * c ^ ((2 - 1) : ℤ).toNat, s1_1⟩
    -- 1.3. def:differentiable-at f := g, from 1.2
    exact s1_2
  -- 2. def:differentiable-on f := g, U := (0, 1), from 1
  exact s1

end Parley.Tests.Stdlib.Derivatives.ASquareIsDifferentiable
