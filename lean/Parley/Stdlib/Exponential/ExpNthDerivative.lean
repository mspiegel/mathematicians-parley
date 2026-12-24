module

public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeValue
public import Parley.Stdlib.Derivatives.NextDerivative
public import Parley.Stdlib.Exponential.DerivativeExp

/-! Written from corpus/stdlib/exponential.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Exponential.ExpNthDerivative

theorem exp_nth_derivative (f : ℝ → ℝ) (hH2 : ∀ x : ℝ, f x = Real.exp x) :
    (∀ k : ℤ, 0 ≤ k → (∀ x : ℝ, x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2 ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x = Real.exp x)) := by
  -- 1. induction on k starting at 0
  intro k h_k
  replace h_k : 0 ≤ k := by omega
  induction k, h_k using LeanBridges.Functions.le_induction with
  | base =>
    -- 1.1. def:nth-derivative
    have s1_1 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).2 (Set.univ : Set ℝ) := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f (Set.univ : Set ℝ)), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f (Set.univ : Set ℝ))) t⟩
    -- 1.2. proof
    intro x
    -- 1.2.1. substitute
    have s1_2_1 : x ∈ (Set.univ : Set ℝ) := by
      have c1 : (Set.univ : Set ℝ) = (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.univ : Set ℝ)) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : x ∈ (Set.univ : Set ℝ) := by exact Set.mem_univ _
      exact row1
    -- 1.2.2. instantiate x := x in H2
    have s1_2_2 : f x = Real.exp x := by exact (hH2 x)
    -- 1.2.3. join 1.2.1, 1.2.2
    have s1_2_3 : x ∈ (Set.univ : Set ℝ) ∧ f x = Real.exp x := ⟨s1_2_1, s1_2_2⟩
    -- 1.2.4. substitute f⁽⁰⁾ = f (line 1.1) into line 1.2.3
    simpa only [(s1_1.symm).value (Set.mem_univ _), ← (s1_1.symm).1] using s1_2_3
  | succ k hK1 hIH =>
    -- 1.3. mun:nth-derivative-function D := ℝ, from H1
    have r474_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
    have s1_3a : (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2 ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_1 (f := f) (D := (Set.univ : Set ℝ)) r474_1 (k := k) hK1)
    have s1_3b : Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2 (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_2 (f := f) (D := (Set.univ : Set ℝ)) r474_1 (k := k) hK1)
    -- 1.4. thm:next-derivative D := ℝ, from H1
    have r478_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
    have s1_4 : LeanBridges.Functions.SameFunction (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (k + 1)).1 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 c) / (x - c) - L) < ε))} (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (k + 1)).2 := by exact (Parley.Stdlib.Derivatives.NextDerivative.next_derivative (D := (Set.univ : Set ℝ)) r478_1 (f := f) (Set.mapsTo_univ _ _) (k := k) hK1)
    -- 1.5. proof
    have s1_5 : ∀ x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2, (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x = Real.exp x := by
      intro x hK2
      -- 1.5.1. mun:in-subset, from K2, 1.3
      -- 1.5.2. instantiate x := x in IH, from 1.5.1
      have s1_5_2a : x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2 := by exact (hIH x).1
      have s1_5_2b : (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x = Real.exp x := by exact (hIH x).2
      -- 1.5.3. restate 1.5.2
      exact s1_5_2b
    -- 1.6. proof
    intro x
    -- 1.6.1. proof
    have s1_6_1 : ∀ y ∈ (Set.Ioo (x - 1) (x + 1) : Set ℝ), y ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2 := by
      intro y hK4
      -- 1.6.1.1. instantiate x := y in IH
      have s1_6_1_1a : y ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2 := by exact (hIH y).1
      have s1_6_1_1b : (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 y = Real.exp y := by exact (hIH y).2
      -- 1.6.1.2. restate 1.6.1.1
      exact s1_6_1_1a
    -- 1.6.2. def:subset, from 1.6.1
    have s1_6_2 : (Set.Ioo (x - 1) (x + 1) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2 := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Ioo (x - 1) (x + 1) : Set ℝ)) (Y := (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2))).mpr s1_6_1
    -- 1.6.3. thm:derivative-exp D := the domain of f⁽ᵏ⁾, h := f⁽ᵏ⁾, c := x, r := 1, from 1.3, 1.5, 1.6.2
    have s1_6_3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 a - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x) / (a - x) - Real.exp x) < ε)) := by exact (Parley.Stdlib.Exponential.DerivativeExp.derivative_exp (D := (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) s1_3a (h := (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1) (Set.mapsTo_univ _ _) (c := x) (r := (1 : ℝ)) (by norm_num) s1_6_2 s1_5)
    -- 1.6.4. thm:derivative-value D := the domain of f⁽ᵏ⁾, f := f⁽ᵏ⁾, c := x, L := exp(x), from 1.3, 1.6.3
    have s1_6_4a : x ∈ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 c) / (x - c) - L) < ε))} := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) s1_3a (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1) (Set.mapsTo_univ _ _) (c := x) (L := Real.exp x) s1_6_3).1
    have s1_6_4b : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 c) / (x - c) - L) < ε)))) x = Real.exp x := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) s1_3a (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1) (Set.mapsTo_univ _ _) (c := x) (L := Real.exp x) s1_6_3).2
    -- 1.6.5. restate 1.6.4
    have s1_6_5 : x ∈ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 c) / (x - c) - L) < ε))} ∧ (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) k).1 c) / (x - c) - L) < ε)))) x = Real.exp x := by exact ⟨s1_6_4a, s1_6_4b⟩
    -- 1.6.6. substitute (f⁽ᵏ⁾)′ = f⁽ᵏ⁺¹⁾ (line 1.4) into line 1.6.5
    simpa only [(s1_4).value (s1_6_5.1), (s1_4).1] using s1_6_5

end Parley.Stdlib.Exponential.ExpNthDerivative
