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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousIdentity

theorem continuous_identity (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ a ∈ D, abs (a - c) < δ → abs ((fun x : ℝ => x) a - (fun x : ℝ => x) c) < ε)))) := by
  -- 1. mun:in-subset, from H1
  have s1 : ∀ x ∈ D, True := by intro x h_x; (trivial)
  -- 2. mun:function-into, from 1
  have s2 : Set.MapsTo (fun x : ℝ => x) D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := (fun x : ℝ => x)) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 3. mun:function-domain Y := ℝ, from 2
  have s3 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := (fun x : ℝ => x)) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 4. mun:subset-self
  have s4 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 5. substitute
  have s5 : D ⊆ D := by
    have c1 : D = D := congrArg (fun t : Set ℝ => t) s3.symm
    have row1 : D ⊆ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s4
    exact row1
  -- 6. proof
  have s6 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (x - c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 6.1. proof
    have s6_1 : ∀ x ∈ D, abs (x - c) < ε → abs (x - c) < ε := by
      intro x hK4
      intro hK5
      -- 6.1.1. restate K5
      exact hK5
    -- 6.2. exhibit, from K3, 6.1
    exact ⟨ε, ⟨hK3, s6_1⟩⟩
  -- 7. D2 f := (the function h on D with h(x) = x), from 5, 6
  exact ⟨s5, s6⟩

end Parley.Stdlib.Continuity.ContinuousIdentity
