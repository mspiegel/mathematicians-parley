module

public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Basic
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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeFunction
public import Parley.Stdlib.Derivatives.FunctionOnItsDomain

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.NthDerivativeFunction

theorem nth_derivative_function (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (k : ℤ) (hH3 : 0 ≤ k) :
    (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 ⊆ (Set.univ : Set ℝ) ∧ Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 (Set.univ : Set ℝ) := by
  -- 1. induction on m starting at 0
  have s1 : ∀ m : ℤ, 0 ≤ m → (∃ E ∈ 𝒫 (Set.univ : Set ℝ), LeanBridges.Functions.HasType (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2 E (Set.univ : Set ℝ)) := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. D5
      have s1_1 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D)) t⟩
      -- 1.2. substitute f⁽⁰⁾ = f (line 1.1) into H2
      have s1_2 : LeanBridges.Functions.HasType (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 D (Set.univ : Set ℝ) := by simpa only [(s1_1.symm).hasType] using hH2
      -- 1.3. exhibit, from H1, 1.2
      exact ⟨D, hH1, s1_2⟩
    | succ m hK1 hK2 =>
      -- 1.4. obtain E from K2
      obtain ⟨E, s1_4a, s1_4b⟩ := hK2
      -- 1.5. mun:derivative-function D := E, f := f⁽ᵐ⁾, from 1.4
      have s1_5 : Set.MapsTo (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε)))) {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε))} (Set.univ : Set ℝ) := by simpa only [s1_4b.1] using (Parley.Stdlib.Derivatives.DerivativeFunction.derivative_function (D := E) s1_4a (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1) (Set.mapsTo_univ _ _))
      -- 1.6. D5
      have s1_6 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 c) / (x - c) - L) < ε))} := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D m hK1), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D m hK1)) t⟩
      -- 1.7. substitute f⁽ᵐ⁺¹⁾ = (f⁽ᵐ⁾)′ (line 1.6) into line 1.5
      have s1_7 : LeanBridges.Functions.HasType (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D (m + 1)).2 {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε))} (Set.univ : Set ℝ) := by simpa only [(s1_6.symm).hasType] using s1_5
      -- 1.8. mun:set-builder-subset
      have s1_8 : {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε))} ⊆ (Set.univ : Set ℝ) := by simpa only [Set.sep_univ, Set.mem_ofPred_eq, gt_iff_lt] using (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun t : ℝ => ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε)))) (X := (Set.univ : Set ℝ)))
      -- 1.9. exhibit, from 1.7, 1.8
      exact ⟨{t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).2) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D m).1 t) / (x - t) - L) < ε))}, s1_8, s1_7⟩
  -- 2. instantiate m := k in line 1
  have s2 : ∃ E ∈ 𝒫 (Set.univ : Set ℝ), LeanBridges.Functions.HasType (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 E (Set.univ : Set ℝ) := by exact (s1 k hH3)
  -- 3. obtain E from line 2
  obtain ⟨E, s3a, s3b⟩ := s2
  -- 4. mun:function-on-its-domain D := E, f := f⁽ᵏ⁾, from 3
  have s4a : (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 ⊆ (Set.univ : Set ℝ) := by simpa only [s3b.1] using (Parley.Stdlib.Derivatives.FunctionOnItsDomain.function_on_its_domain (D := E) s3a (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1) (Set.mapsTo_univ _ _)).1
  have s4b : Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 (Set.univ : Set ℝ) := by simpa only [s3b.1] using (Parley.Stdlib.Derivatives.FunctionOnItsDomain.function_on_its_domain (D := E) s3a (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1) (Set.mapsTo_univ _ _)).2
  exact ⟨s4a, s4b⟩

end Parley.Stdlib.Derivatives.NthDerivativeFunction
