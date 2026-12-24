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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/a-real-number-in-a-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARealNumberInADomain.ARealNumberInADomain

theorem a_real_number_in_a_domain (f : ℝ → ℝ) :
    (∀ x : ℝ, x ∈ (Set.univ : Set ℝ)) := by
  -- 1. proof
  intro x
  -- 1.1. substitute
  have c1 : (Set.univ : Set ℝ) = (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.univ : Set ℝ)) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
  have row1 : x ∈ (Set.univ : Set ℝ) := by exact Set.mem_univ _
  exact row1

end Parley.Tests.Elaborator.ARealNumberInADomain.ARealNumberInADomain
