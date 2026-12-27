module

public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Derivatives

theorem nthDerivative_exists (f : ℝ → ℝ) (D_f : Set ℝ) :
    ∃ F : ℤ → (ℝ → ℝ) × Set ℝ, F 0 = (f, D_f) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (F k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((F k).1 x - (F k).1 c) / (x - c) - L) < ε)))), {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (F k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((F k).1 x - (F k).1 c) / (x - c) - L) < ε))})) := by
  obtain ⟨H, hH⟩ := LeanBridges.Functions.recursion_exists (R := (ℝ → ℝ) × Set ℝ) LeanBridges.Functions.below_wf (fun i : ℤ => i) (fun i F => if hyp : i = 0 then (f, D_f) else (if hyp : 1 ≤ i then ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 x - (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 c) / (x - c) - L) < ε)))), {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 x - (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 c) / (x - c) - L) < ε))}) else default))
  refine ⟨H, ?_, ?_⟩
  · rw [hH 0]; dsimp only; rw [dite_eq_left (show (0 : ℤ) = 0 by omega)]
  · intro k hk; rw [hH (k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_left (show 1 ≤ k + 1 by omega)]; simp only [add_sub_cancel_right]

noncomputable def nthDerivative (f : ℝ → ℝ) (D_f : Set ℝ) :
    ℤ → (ℝ → ℝ) × Set ℝ :=
  Classical.choose (nthDerivative_exists f D_f)

theorem nthDerivative_rule_1 (f : ℝ → ℝ) (D_f : Set ℝ) :
    (Parley.Items.Stdlib.Derivatives.nthDerivative f D_f) 0 = (f, D_f) := by
  exact (Classical.choose_spec (nthDerivative_exists f D_f)).1

theorem nthDerivative_rule_2 (f : ℝ → ℝ) (D_f : Set ℝ) :
    ∀ k : ℤ, 0 ≤ k → (Parley.Items.Stdlib.Derivatives.nthDerivative f D_f) (k + 1) = ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ ((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f) k).1 x - ((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f) k).1 c) / (x - c) - L) < ε)))), {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ ((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f) k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f) k).1 x - ((Parley.Items.Stdlib.Derivatives.nthDerivative f D_f) k).1 c) / (x - c) - L) < ε))}) := by
  exact (Classical.choose_spec (nthDerivative_exists f D_f)).2

theorem mun_nth_derivative_function_1 (f : ℝ → ℝ) (D : Set ℝ) (h1 : D ⊆ (Set.univ : Set ℝ)) (k : ℤ) (h2 : 0 ≤ k) :
    (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 ⊆ (Set.univ : Set ℝ) :=
  fun _ _ => trivial

theorem mun_nth_derivative_function_2 (f : ℝ → ℝ) (D : Set ℝ) (h1 : D ⊆ (Set.univ : Set ℝ)) (k : ℤ) (h2 : 0 ≤ k) :
    Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 (Set.univ : Set ℝ) :=
  fun _ _ => trivial

theorem def_has_derivative (f : ℝ → ℝ) (D_f : Set ℝ) (L : ℝ) (c : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) ↔ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :=
  Iff.rfl

theorem def_has_derivative_congr_f (f : ℝ → ℝ) (D_f : Set ℝ) (L : ℝ) (c : ℝ) (f' : ℝ → ℝ) (D_f' : Set ℝ) (h' : LeanBridges.Functions.SameFunction f f' D_f D_f') :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) ↔ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f') ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f' x - f' c) / (x - c) - L) < ε))) :=
  by respects_function h'

theorem def_differentiable_at (f : ℝ → ℝ) (D_f : Set ℝ) (c : ℝ) :
    (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) ↔ (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :=
  Iff.rfl

theorem def_differentiable_at_congr_f (f : ℝ → ℝ) (D_f : Set ℝ) (c : ℝ) (f' : ℝ → ℝ) (D_f' : Set ℝ) (h' : LeanBridges.Functions.SameFunction f f' D_f D_f') :
    (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) ↔ (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f') ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f' x - f' c) / (x - c) - L) < ε))) :=
  by respects_function h'

theorem def_differentiable_on (U : Set ℝ) (f : ℝ → ℝ) (D_f : Set ℝ) :
    (∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) ↔ (∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :=
  Iff.rfl

theorem def_differentiable_on_congr_f (U : Set ℝ) (f : ℝ → ℝ) (D_f : Set ℝ) (f' : ℝ → ℝ) (D_f' : Set ℝ) (h' : LeanBridges.Functions.SameFunction f f' D_f D_f') :
    (∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) ↔ (∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f') ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f' x - f' c) / (x - c) - L) < ε))) :=
  by respects_function h'

theorem def_derivative (f : ℝ → ℝ) (D_f : Set ℝ) :
    LeanBridges.Functions.SameFunction (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} :=
  by rfl

end Parley.Items.Stdlib.Derivatives
