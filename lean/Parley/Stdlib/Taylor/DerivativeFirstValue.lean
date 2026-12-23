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
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Parley.Items.Stdlib.Functions

/-! Written from corpus/stdlib/taylor.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Taylor.DerivativeFirstValue

theorem derivative_first_value (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (E : Set ℝ) (hH3 : E ⊆ (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (hH5 : LeanBridges.Functions.SameFunction g (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) E {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))}) (k : ℤ) (hH6 : 0 ≤ k) (c : ℝ) (hH7 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2) :
    (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 c = (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).1 c := by
  -- 1. induction on m starting at 0
  have s1 : ∀ m : ℤ, 0 ≤ m → LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative g E m).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative g E m).2 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2 := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. def:nth-derivative
      have s1_1 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D)) t⟩
      -- 1.2. def:nth-derivative
      have s1_2 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 + 1 : ℤ)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 + 1 : ℤ)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c) / (x - c) - L) < ε))} := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D (0 : ℤ) (by norm_num)), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D (0 : ℤ) (by norm_num))) t⟩
      -- 1.3. substitute f⁽⁰⁾ = f (line 1.1) into line 1.2
      have s1_3 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 + 1 : ℤ)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 + 1 : ℤ)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} := by simpa only [↓Parley.Items.Stdlib.Derivatives.def_differentiable_at_congr_f (h' := s1_1), ↓Parley.Items.Stdlib.Derivatives.def_has_derivative_congr_f (h' := s1_1)] using s1_2
      -- 1.4. def:nth-derivative
      have s1_4 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative g E (0 : ℤ)).1 g (Parley.Items.Stdlib.Derivatives.nthDerivative g E (0 : ℤ)).2 E := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 g E), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 g E)) t⟩
      -- 1.5. transitivity, from 1.4, H5
      have s1_5 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative g E (0 : ℤ)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative g E (0 : ℤ)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} := by exact LeanBridges.Functions.SameFunction.trans s1_4 hH5
      -- 1.6. transitivity, from 1.5, 1.3
      exact LeanBridges.Functions.SameFunction.trans s1_5 s1_3.symm
    | succ m hK1 hK2 =>
      -- 1.7. def:nth-derivative
      have s1_7 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative g E (m + 1)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative g E m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative g E m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative g E m).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative g E (m + 1)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative g E m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative g E m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative g E m).1 c) / (x - c) - L) < ε))} := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 g E m hK1), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 g E m hK1)) t⟩
      -- 1.8. substitute g⁽ᵐ⁾ = f⁽ᵐ⁺¹⁾ (K2) into line 1.7
      have s1_8 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative g E (m + 1)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative g E (m + 1)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 c) / (x - c) - L) < ε))} := by simpa only [↓Parley.Items.Stdlib.Derivatives.def_differentiable_at_congr_f (h' := hK2), ↓Parley.Items.Stdlib.Derivatives.def_has_derivative_congr_f (h' := hK2)] using s1_7
      -- 1.9. def:nth-derivative
      have s1_9 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1 + 1)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1 + 1)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 c) / (x - c) - L) < ε))} := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D (m + 1) (add_nonneg (hK1) (by norm_num))), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D (m + 1) (add_nonneg (hK1) (by norm_num)))) t⟩
      -- 1.10. transitivity, from 1.8, 1.9
      exact LeanBridges.Functions.SameFunction.trans s1_8 s1_9.symm
  -- 2. instantiate m := k in line 1
  have s2 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).2 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 := by exact (s1 k hH6)
  -- 3. restate 2
  have s3 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).2 := by exact s2.symm
  -- 4. mun:nth-derivative-function k := k + 1, from H1
  have s4a : (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_1 (f := f) (D := D) hH1 (k := k + 1) (add_nonneg (hH6) (by norm_num)))
  have s4b : Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_2 (f := f) (D := D) hH1 (k := k + 1) (add_nonneg (hH6) (by norm_num)))
  -- 5. mun:nth-derivative-function D := E, f := g, from H3
  have s5a : (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).2 ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_1 (f := g) (D := E) hH3 (k := k) hH6)
  have s5b : Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).2 (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_2 (f := g) (D := E) hH3 (k := k) hH6)
  -- 6. mun:equal-functions-at-a-point X := the domain of f⁽ᵏ⁺¹⁾, Y := the domain of g⁽ᵏ⁾, f := f⁽ᵏ⁺¹⁾, g := g⁽ᵏ⁾, Z := ℝ, from H7, 3, 4, 5
  exact (Parley.Items.Stdlib.Functions.mun_equal_functions_at_a_point_2 (X := (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).2) (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1) (g := (Parley.Items.Stdlib.Derivatives.nthDerivative g E k).1) (c := c) (Z := (Set.univ : Set ℝ)) s3 hH7 (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _))

end Parley.Stdlib.Taylor.DerivativeFirstValue
