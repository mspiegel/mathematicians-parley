module

public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Filter.Defs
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativePointInDomain
public import Parley.Stdlib.Derivatives.DerivativeRealOn

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeType

theorem derivative_type (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (hH3 : ∀ c ∈ D, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    LeanBridges.Functions.HasType (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} D (Set.univ : Set ℝ) := by
  -- 1. D3 U := D, from H3
  have s1 : ∀ c ∈ D, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH3
  -- 2. proof
  have s2 : ∀ t ∈ {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))}, t ∈ D := by
    intro t hK1
    -- 2.1. def:set-builder u := t, from K1
    have s2_1 : True ∧ (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))) := ⟨by trivial, (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε)))) (X := (Set.univ : Set ℝ)) (u := t))).mp (by simpa only [Set.mem_ofPred_eq, gt_iff_lt, Set.sep_univ] using hK1)).2⟩
    -- 2.2. D2 c := t, from 2.1
    have s2_2 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε)) := s2_1.2
    -- 2.3. obtain L from line 2.2
    obtain ⟨L, s2_3⟩ := s2_2
    -- 2.4. mun:derivative-point-in-domain c := t, from H1, 2.1, 2.3
    exact (Parley.Stdlib.Derivatives.DerivativePointInDomain.derivative_point_in_domain (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := t) (L := L) s2_3)
  -- 3. proof
  have s3 : ∀ t ∈ D, t ∈ {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))} := by
    intro t hK2
    -- 3.1. mun:in-subset, from H1, K2
    -- 3.2. instantiate c := t in line 1, from K2
    have s3_2 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε)) := by exact (s1 t hK2)
    -- 3.3. def:set-builder u := t, from 3.1, 3.2
    simpa only [Filter.univ_mem, Set.mem_ofPred_eq, Set.mem_sep_iff, Set.mem_univ, true_and, true_implies] using ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε)))) (X := (Set.univ : Set ℝ)) (u := t))).mpr ⟨Set.mem_univ _, s3_2⟩
  -- 4. axi:extensionality, from 2, 3
  have s4 : {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))} = D := by exact (Parley.Items.Stdlib.Sets.axi_extensionality (X := {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))}) (Y := D) s2 s3)
  -- 5. D4
  have s5 : LeanBridges.Functions.SameFunction (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) (fun t : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun y => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - y) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))} := LeanBridges.Functions.SameFunction.refl (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))}
  -- 6. mun:function-by-rule-on A := {t ∈ ℝ : f is differentiable at t}, E := (the map sending t ∈ {t ∈ ℝ : f is differentiable at t} to the y ∈ ℝ such that f has derivative y at t)
  -- 7. substitute
  have s7 : {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} = D := by
    have c2 : {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((f x - f t) / (x - t) - L) < ε))} = D := congrArg (fun u : Set ℝ => u) s4
    have row2 : {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} = D := Eq.subst (motive := (fun u : Set ℝ => {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} = u)) c2 rfl
    exact row2
  -- 8. mun:subset-self X := D
  have s8 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 9. mun:derivative-real-on U := D, from H1, H3, 8
  have s9 : ∀ x ∈ D, True := by intro x h_x; (exact_mod_cast (Parley.Stdlib.Derivatives.DerivativeRealOn.derivative_real_on (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (U := D) s8 hH3 (x := x) h_x))
  -- 10. mun:function-into E := f′, X := D, Y := ℝ, from 7, 9
  exact ⟨s7, (Parley.Items.Stdlib.Functions.mun_function_into (E := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))))) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))⟩

end Parley.Stdlib.Derivatives.DerivativeType
