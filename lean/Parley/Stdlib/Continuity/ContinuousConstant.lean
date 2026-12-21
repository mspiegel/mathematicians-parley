module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousConstant

theorem continuous_constant (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (C : ℝ) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ a ∈ D, abs (a - c) < δ → abs ((fun x : ℝ => C) a - (fun x : ℝ => C) c) < ε)))) := by
  -- 1. membership
  have s1 : ∀ x ∈ D, True := by intro x h_x; exact by trivial
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo (fun x : ℝ => C) D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := (fun x : ℝ => C)) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 3. mun:function-domain Y := ℝ, from 2
  have s3 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := (fun x : ℝ => C)) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 4. mun:subset-self
  have s4 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 5. substitute
  have s5 : D ⊆ D := by
    have c1 : D = D := congrArg (fun t : Set ℝ => t) s3.symm
    have row1 : D ⊆ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s4
    exact row1
  -- 6. algebra
  have s6 : C - C = 0 := by ring1
  -- 7. proof
  have s7 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (C - C) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 7.1. calculation
    have s7_1 : abs (C - C) = 0 := by
      calc abs (C - C) = abs 0 := congrArg (fun t : ℝ => abs t) s6
        _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
    -- 7.2. transitivity, from K3, 7.1
    have s7_2 : abs (C - C) < ε := by exact Eq.trans_lt s7_1.symm.symm hK3
    -- 7.3. proof
    have s7_3 : ∀ x ∈ D, abs (x - c) < 1 → abs (C - C) < ε := by
      intro x hK4
      intro hK5
      -- 7.3.1. restate 7.2
      exact s7_2
    -- 7.4. exhibit, from 7.3
    exact ⟨(1 : ℝ), ⟨by norm_num, s7_3⟩⟩
  -- 8. D2 f := (the function h on D with h(x) = C), from 5, 7
  exact ⟨s5, s7⟩

end Parley.Stdlib.Continuity.ContinuousConstant
