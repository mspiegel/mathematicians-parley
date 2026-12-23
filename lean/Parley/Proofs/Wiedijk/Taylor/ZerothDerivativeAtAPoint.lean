module

public import Functions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.ZerothDerivativeAtAPoint

theorem zeroth_derivative_at_a_point (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH3 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2) :
    (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c = f c := by
  -- 1. def:nth-derivative
  have s1 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D)) t⟩
  -- 2. mun:nth-derivative-function k := 0, from H1, H2
  have s2a : (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_1 (f := f) (D := D) hH1 (k := (0 : ℤ)) (by norm_num))
  have s2b : Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_2 (f := f) (D := D) hH1 (k := (0 : ℤ)) (by norm_num))
  -- 3. mun:equal-functions-at-a-point X := the domain of f⁽⁰⁾, Y := D, f := f⁽⁰⁾, g := f, Z := ℝ, from H2, H3, 1, 2
  exact (Parley.Items.Stdlib.Functions.mun_equal_functions_at_a_point_2 (X := (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2) (Y := D) (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1) (g := f) (c := c) (Z := (Set.univ : Set ℝ)) s1 hH3 (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _))

end Parley.Proofs.Wiedijk.Taylor.ZerothDerivativeAtAPoint
