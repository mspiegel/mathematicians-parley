module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativePointInDomain

theorem derivative_point_in_domain (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    c ∈ D := by
  -- 1. D1, from H5
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH5
  -- 2. instantiate ε := 1 in line 1
  have r108_1 : (0 : ℤ) < 1 := by norm_num
  have s2 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < 1) := by exact (s1 (1 : ℝ) (by norm_num))
  -- 3. obtain δ from line 2
  obtain ⟨δ, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2
  -- 4. inequalities
  have s4 : c - δ < c := by linarith only [s3a]
  -- 5. inequalities
  have s5 : c < c + δ := by linarith only [s3a]
  -- 6. def:open-interval a := c − δ, b := c + δ, x := c, from 4, 5
  have s6 : c ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := c) (a := c - δ) (b := c + δ))).mpr ⟨⟨by trivial, s4⟩, s5⟩
  -- 7. mun:in-subset, from 3, 6
  have s7 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - δ) (c + δ) : Set ℝ)) (Y := D) (u := c) s3b s6)
  -- 8. substitute
  have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  have row1 : c ∈ D := Eq.subst (motive := (fun t : Set ℝ => c ∈ t)) c1 s7
  exact row1

end Parley.Stdlib.Derivatives.DerivativePointInDomain
