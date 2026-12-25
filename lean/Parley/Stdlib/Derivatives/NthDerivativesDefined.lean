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
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Basic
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Derivatives.DerivativeDomain
public import Parley.Stdlib.Derivatives.DerivativeFunction
public import Parley.Stdlib.Derivatives.FunctionOnItsDomain

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.NthDerivativesDefined

theorem nth_derivatives_defined (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (k : ℤ) (hH3 : 0 ≤ k) (c : ℝ) (hH4 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2) :
    (∀ j : ℤ, j ∈ Finset.Icc 0 k → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D j).2) := by
  -- 1. induction on m starting at 0
  have s1 : ∀ m : ℤ, 0 ≤ m → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2 → (∀ j : ℤ, j ∈ Finset.Icc 0 m → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D j).2) := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. proof
      intro hA1
      intro j hK1
      have hK1_bounds := Finset.mem_Icc.mp hK1
      -- 1.1.1. mun:range-bounds a := 0, b := 0, from K1
      have s1_1_1 : 0 ≤ j := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (0 : ℤ)) (b := (0 : ℤ)) (k := j) hK1)
      -- 1.1.2. mun:range-bounds a := 0, b := 0, from K1
      have s1_1_2 : j ≤ 0 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := (0 : ℤ)) (k := j) hK1)
      -- 1.1.3. antisymmetry, from 1.1.1, 1.1.2
      have s1_1_3 : j = 0 := le_antisymm s1_1_2 s1_1_1
      -- 1.1.4. substitute j = 0 (line 1.1.3) into A1
      exact Eq.subst (motive := (fun t : ℤ => c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D t).2)) s1_1_3.symm hA1
    | succ m hK2 hIH =>
      intro hA2
      intro j hK3
      have hK3_bounds := Finset.mem_Icc.mp hK3
      -- 1.2. mun:nth-derivative-function k := m, from H1
      have s1_2a : (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2 ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_1 (f := f) (D := D) hH1 (k := m) hK2)
      have s1_2b : Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2 (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_2 (f := f) (D := D) hH1 (k := m) hK2)
      -- 1.3. mun:nth-derivative-function k := m + 1, from H1
      have s1_3a : (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2 ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_1 (f := f) (D := D) hH1 (k := m + 1) (add_nonneg (hK2) (by norm_num)))
      have s1_3b : Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2 (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_2 (f := f) (D := D) hH1 (k := m + 1) (add_nonneg (hK2) (by norm_num)))
      -- 1.4. mun:derivative-function D := the domain of f⁽ᵐ⁾, f := f⁽ᵐ⁾, from 1.2
      have s1_4 : Set.MapsTo (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε)))) {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε))} (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Derivatives.DerivativeFunction.derivative_function (D := (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) s1_2a (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1) (Set.mapsTo_univ _ _))
      -- 1.5. mun:set-builder-subset
      have s1_5 : {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε))} ⊆ (Set.univ : Set ℝ) := by simpa only [Set.sep_univ, Set.mem_ofPred_eq, gt_iff_lt] using (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun t : ℝ => ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε)))) (X := (Set.univ : Set ℝ)))
      -- 1.6. mun:function-on-its-domain D := {t ∈ ℝ : f⁽ᵐ⁾ is differentiable at t}, f := (f⁽ᵐ⁾)′, from 1.4, 1.5
      have s1_6a : {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε))} ⊆ (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Derivatives.FunctionOnItsDomain.function_on_its_domain (D := {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε))}) s1_5 (f := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε))))) (Set.mapsTo_univ _ _)).1
      have s1_6b : Set.MapsTo (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε))} (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Derivatives.FunctionOnItsDomain.function_on_its_domain (D := {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε))}) s1_5 (f := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε))))) (Set.mapsTo_univ _ _)).2
      -- 1.7. D5
      have s1_7 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε))} := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D m hK2), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D m hK2)) t⟩
      -- 1.8. mun:equal-functions-at-a-point X := the domain of f⁽ᵐ⁺¹⁾, Y := the domain of (f⁽ᵐ⁾)′, f := f⁽ᵐ⁺¹⁾, g := (f⁽ᵐ⁾)′, Z := ℝ, from A2, 1.3, 1.6, 1.7
      have s1_8 : c ∈ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε))} := by exact (Parley.Items.Stdlib.Functions.mun_equal_functions_at_a_point_1 (X := (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2) (Y := {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε))}) (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1) (g := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε))))) (c := c) (Z := (Set.univ : Set ℝ)) s1_7 hA2 (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _))
      -- 1.9. mun:derivative-domain D := the domain of f⁽ᵐ⁾, f := f⁽ᵐ⁾, from 1.2, 1.8
      have s1_9 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2 := by exact (Parley.Stdlib.Derivatives.DerivativeDomain.derivative_domain (D := (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) s1_2a (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1) (Set.mapsTo_univ _ _) (c := c) s1_8).1
      -- 1.10. mun:modus-ponens, from IH, 1.9
      have s1_10 : ∀ i : ℤ, i ∈ Finset.Icc 0 m → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D i).2 := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) (Q := ∀ i : ℤ, i ∈ Finset.Icc 0 m → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D i).2) hIH s1_9)
      -- 1.11. axi:excluded-middle P := j ≤ m
      have s1_11 : j ≤ m ∨ ¬ j ≤ m := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := j ≤ m))
      -- 1.12. cases, from 1.11
      rcases s1_11 with hC1 | hC2
      · skip
        -- 1.12.1. def:range-between k := j, a := 0, b := m
        have r5222_1 : 0 ≤ j := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (0 : ℤ)) (b := m + 1) (k := j) hK3)
        have r5222_2 : j ≤ m := by exact hC1
        have s1_12_1 : j ∈ Finset.Icc (0 : ℤ) m := ((Parley.Items.Stdlib.Sums.def_range_between (k := j) (a := (0 : ℤ)) (b := m))).mpr ⟨r5222_1, r5222_2⟩
        -- 1.12.2. instantiate i := j in line 1.10, from 1.12.1
        exact (s1_10 j s1_12_1)
      · skip
        -- 1.12.3. mun:range-bounds a := 0, b := m + 1, from K3
        have s1_12_3 : j ≤ m + 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := m + 1) (k := j) hK3)
        -- 1.12.4. inequalities, from C2
        have s1_12_4 : m < j := by linarith only [hC2]
        -- 1.12.5. mun:integer-step n := j, from 1.12.4
        have s1_12_5 : m + 1 ≤ j := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := m) (n := j) s1_12_4)
        -- 1.12.6. antisymmetry, from 1.12.3, 1.12.5
        have s1_12_6 : j = m + 1 := le_antisymm s1_12_3 s1_12_5
        -- 1.12.7. substitute j = m + 1 (line 1.12.6) into A2
        exact Eq.subst (motive := (fun t : ℤ => c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D t).2)) s1_12_6.symm hA2
  -- 2. instantiate m := k in line 1, from H4
  exact (s1 k hH3 hH4)

end Parley.Stdlib.Derivatives.NthDerivativesDefined
