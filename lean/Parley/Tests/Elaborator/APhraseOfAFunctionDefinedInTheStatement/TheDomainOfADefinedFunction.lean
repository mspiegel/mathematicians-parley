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

/-! Written from tests/elaborator/a-phrase-of-a-function-defined-in-the-statement.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseOfAFunctionDefinedInTheStatement.TheDomainOfADefinedFunction

theorem the_domain_of_a_defined_function (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (q : ℝ → ℝ) (hD1 : ∀ x : ℝ, x ∈ D → q x = (1 : ℝ)) (hH2 : Set.MapsTo q D (Set.univ : Set ℝ)) :
    D = D := by
  -- 1. mun:function-domain, from H2
  exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := q) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))

end Parley.Tests.Elaborator.APhraseOfAFunctionDefinedInTheStatement.TheDomainOfADefinedFunction
