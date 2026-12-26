module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/setmm/constant-function-continuous.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.ConstantFunctionContinuous.ConstantFunctionContinuous

theorem constant_function_continuous (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (k : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (hH4 : ∀ x ∈ D, f x = k) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)))) := by
  -- 1. mun:subset-self
  have s1 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 2. substitute
  have s2 : D ⊆ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : D ⊆ D := by exact s1
    exact row1
  -- 3. proof
  have s3 : ∀ a ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - a) < δ → abs (f x - f a) < ε)) := by
    intro a hK1
    intro ε
    intro hA1
    -- 3.1. proof
    have s3_1 : ∀ x ∈ D, abs (x - a) < 1 → abs (f x - f a) < ε := by
      intro x hK3
      intro hA2
      -- 3.1.1. instantiate x := x in H4, from K3
      have s3_1_1 : f x = k := by exact (hH4 x hK3)
      -- 3.1.2. instantiate x := a in H4, from K1
      have s3_1_2 : f a = k := by exact (hH4 a hK1)
      -- 3.1.3. algebra, from 3.1.1, 3.1.2
      have s3_1_3 : f x - f a = 0 := by linear_combination s3_1_1 + (-1) * s3_1_2
      -- 3.1.4. calculation
      calc abs (f x - f a) = abs 0 := congrArg (fun t : ℝ => abs t) s3_1_3
        _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
        _ < ε := hA1
    -- 3.2. exhibit, from 3.1
    exact ⟨(1 : ℝ), ⟨by norm_num, s3_1⟩⟩
  -- 4. def:continuous-on, from 2, 3
  exact ⟨s2, s3⟩

end Parley.Proofs.Setmm.ConstantFunctionContinuous.ConstantFunctionContinuous
