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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Tests.Elaborator.ADefineSpeakingOfADomain

/-! Written from tests/elaborator/a-define-speaking-of-a-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineSpeakingOfADomain.AFunctionDefinedAboveAPoint

theorem a_function_defined_above_a_point (I : Set ℝ) (hH1 : I ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f I (Set.univ : Set ℝ)) (c : ℝ) (hH4 : c + 1 ∈ I) :
    (∃ x ∈ I, x > c) := by
  -- 1. substitute
  have s1 : c + 1 ∈ I := by
    have c1 : I = I := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := I) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : c + 1 ∈ I := Eq.subst (motive := (fun t : Set ℝ => c + 1 ∈ t)) c1 hH4
    exact row1
  -- 2. inequalities
  have s2 : c + 1 > c := by linarith
  -- 3. exhibit, from 1, 2
  have s3 : ∃ x ∈ I, x > c := ⟨c + 1, s1, s2⟩
  -- 4. D1, from 3
  exact s3

end Parley.Tests.Elaborator.ADefineSpeakingOfADomain.AFunctionDefinedAboveAPoint
