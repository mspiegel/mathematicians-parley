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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ContinuousAtEpsilon
public import Parley.Stdlib.Derivatives.Fermat

/-! Written from tests/stdlib/derivative-theorems.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.DerivativeTheorems.AFlatTangentWhereContinuousAndHighest

theorem a_flat_tangent_where_continuous_and_highest (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (u : ℝ → ℝ) (hH2 : Set.MapsTo u A (Set.univ : Set ℝ)) (U : Set ℝ) (hH3 : U ⊆ A) (t : ℝ) (hH4 : t ∈ U) (hH5 : t ∈ A ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) \ ({t} : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs (u x - u t) < ε)))) (hH6 : ∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - L) < ε))) (hH7 : ∀ y ∈ A, abs (y - t) < 1 → u y ≤ u t) :
    ((∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - 0) < ε))) ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ y ∈ A, abs (y - t) < δ → abs (u y - u t) < ε)))) := by
  -- 1. mun:in-subset, from H3, H4
  have s1 : t ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := U) (Y := A) (u := t) hH3 hH4)
  -- 2. def:differentiable-on f := u, from H6
  have s2 : ∀ c ∈ U, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - L) < ε)) := hH6
  -- 3. instantiate c := t in line 2, from H4
  have s3 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - L) < ε)) := by exact (s2 t hH4)
  -- 4. def:differentiable-at f := u, c := t, from 3
  have s4 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - L) < ε)) := s3
  -- 5. obtain M from line 4
  obtain ⟨M, s5⟩ := s4
  -- 6. thm:fermat D := A, f := u, c := t, L := M, r := 1, from H1, H7, 1, 5
  have s6 : M = 0 := by exact (Parley.Stdlib.Derivatives.Fermat.fermat (D := A) hH1 (f := u) (Set.mapsTo_univ _ _) (c := t) s1 (L := M) (r := (1 : ℝ)) (by norm_num) hH7 s5)
  -- 7. substitute M = 0 (line 6) into line 5
  have s7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - 0) < ε)) := Eq.subst (motive := (fun w : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((u x - u t) / (x - t) - w) < ε)))) s6 s5
  -- 8. mun:in-subset, from H1, 1
  -- 9. thm:continuous-at-epsilon D := A, f := u, c := t, from H1, H5, 8
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ y ∈ A, abs (y - t) < δ → abs (u y - u t) < ε)) := by exact (Parley.Stdlib.Continuity.ContinuousAtEpsilon.continuous_at_epsilon (D := A) hH1 (f := u) (Set.mapsTo_univ _ _) (c := t) hH5)
  -- 10. join 7, 9
  exact ⟨s7, s9⟩

end Parley.Tests.Stdlib.DerivativeTheorems.AFlatTangentWhereContinuousAndHighest
