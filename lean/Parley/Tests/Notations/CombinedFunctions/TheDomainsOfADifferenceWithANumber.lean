module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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

/-! Written from tests/notations/combined-functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.CombinedFunctions.TheDomainsOfADifferenceWithANumber

theorem the_domains_of_a_difference_with_a_number (I : Set ℝ) (hH1 : I ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f I (Set.univ : Set ℝ)) (c : ℝ) :
    I = I := by
  -- 1. calculation
  calc I = I := by exact (Parley.Items.Stdlib.Functions.mun_function_minus_number_domain (X := I) (f := f) (c := c))
    _ = I := by exact (Parley.Items.Stdlib.Functions.mun_number_minus_function_domain (X := I) (f := f) (c := c)).symm

end Parley.Tests.Notations.CombinedFunctions.TheDomainsOfADifferenceWithANumber
