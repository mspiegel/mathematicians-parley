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

/-! Written from tests/notations/combined-functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.CombinedFunctions.TheDomainOfASum

theorem the_domain_of_a_sum (I : Set ℝ) (hH1 : I ⊆ (Set.univ : Set ℝ)) (J : Set ℝ) (hH2 : J ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f I (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g J (Set.univ : Set ℝ)) :
    I ∩ J = I ∩ J := by
  -- 1. mun:function-domain, from H3
  have s1 : I = I := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := I) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 2. mun:function-domain, from H4
  have s2 : J = J := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := J) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 3. calculation
  calc I ∩ J = I ∩ J := by exact (Parley.Items.Stdlib.Functions.mun_function_sum_domain (X := I) (f := f) (Y := J) (g := g))
    _ = I ∩ J := congrArg (fun t : Set ℝ => t ∩ J) s1
    _ = I ∩ J := congrArg (fun t : Set ℝ => I ∩ t) s2

end Parley.Tests.Notations.CombinedFunctions.TheDomainOfASum
