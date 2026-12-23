module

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
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.FunctionOnItsDomain

theorem function_on_its_domain (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) :
    D ⊆ (Set.univ : Set ℝ) ∧ Set.MapsTo f D (Set.univ : Set ℝ) := by
  -- 1. mun:function-domain, from H2
  have s1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 2. substitute the domain of f = D (line 1) into H1
  have s2 : D ⊆ (Set.univ : Set ℝ) := by exact hH1
  -- 3. substitute the domain of f = D (line 1) into H2
  have s3 : Set.MapsTo f D (Set.univ : Set ℝ) := by exact hH2
  -- 4. join 2, 3
  have s4a : D ⊆ (Set.univ : Set ℝ) := s2
  have s4b : Set.MapsTo f D (Set.univ : Set ℝ) := s3
  exact ⟨s4a, s4b⟩

end Parley.Stdlib.Derivatives.FunctionOnItsDomain
