module

public import Reasoning
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Notation.Pi.Defs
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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeDifference
public import Parley.Stdlib.Derivatives.DerivativeLinear
public import Parley.Stdlib.Derivatives.DerivativeReal
public import Parley.Stdlib.Derivatives.DerivativeValue
public import Parley.Stdlib.Functions.FunctionDifferenceType

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.DerivativeOfADifference

theorem derivative_of_a_difference (f : ℝ → ℝ) (hH2 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (g : ℝ → ℝ) (hH4 : ∀ x : ℝ, g x = 3 * x) :
    (∀ x : ℝ, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ) ∩ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f - g) x - (f - g) c) / (x - c) - L) < ε)))) x = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - 3) := by
  -- 1. def:differentiable-on U := ℝ, from H2
  have s1 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH2
  -- 2. mun:function-difference-type X := ℝ, Y := ℝ
  have r322_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  have s2 : Set.MapsTo (f - g) ((Set.univ : Set ℝ) ∩ (Set.univ : Set ℝ)) (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Functions.FunctionDifferenceType.function_difference_type (X := (Set.univ : Set ℝ)) r322_1 (Y := (Set.univ : Set ℝ)) r322_1 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _))
  -- 3. proof
  intro x
  -- 3.1. instantiate c := x in line 1
  have s3_1 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - L) < ε)) := by exact (s1 x)
  -- 3.2. thm:derivative-real D := ℝ, c := x, from 3.1
  have r333_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  have s3_2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((f a - f x) / (a - x) - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeReal.derivative_real (D := (Set.univ : Set ℝ)) r333_1 (f := f) (Set.mapsTo_univ _ _) (c := x) s3_1).2
  -- 3.3. thm:derivative-linear D := ℝ, h := g, m := 3, b := 0, c := x, r := 1, from H4
  have r337_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  have r337_2 : (Set.Ioo (x - 1) (x + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := x - 1) (b := x + 1))
  have s3_3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - 3) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLinear.derivative_linear (D := (Set.univ : Set ℝ)) r337_1 (h := g) (Set.mapsTo_univ _ _) (m := (3 : ℝ)) (b := (0 : ℝ)) (c := x) (r := (1 : ℝ)) (by norm_num) r337_2 (by simpa only [Set.mem_univ, forall_const, add_zero] using hH4))
  -- 3.4. thm:derivative-difference D := ℝ, E := ℝ, c := x, L := f′(x), M := 3, from 3.2, 3.3
  have r342_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  have s3_4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ) ∩ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs (((f - g) a - (f - g) x) / (a - x) - ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - 3)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeDifference.derivative_difference (D := (Set.univ : Set ℝ)) r342_1 (E := (Set.univ : Set ℝ)) r342_1 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) (c := x) (L := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x) (M := (3 : ℝ)) s3_2 s3_3)
  -- 3.5. thm:derivative-value D := ℝ ∩ ℝ, f := f − g, c := x, L := f′(x) − 3, from 2, 3.4
  have r346_1 : (Set.univ : Set ℝ) ∩ (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_intersection_subset (Y := (Set.univ : Set ℝ)) (Z := (Set.univ : Set ℝ)))
  exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.univ : Set ℝ) ∩ (Set.univ : Set ℝ)) r346_1 (f := (f - g)) (Set.mapsTo_univ _ _) (c := x) (L := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - 3) s3_4).2

end Parley.Tests.Stdlib.Derivatives.DerivativeOfADifference
