module

public import Functions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/an-item-cited-at-a-derivative.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnItemCitedAtADerivative.TheDomainOfASymbolObtained

theorem the_domain_of_a_symbol_obtained (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (k : ℤ) (hH3 : 0 ≤ k) (hH4 : ∃ E ∈ 𝒫 (Set.univ : Set ℝ), LeanBridges.Functions.HasType (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 E (Set.univ : Set ℝ)) :
    (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 ⊆ (Set.univ : Set ℝ) := by
  -- 1. obtain E from H4
  obtain ⟨E, s1a, s1b⟩ := hH4
  -- 2. mun:function-domain, from 1
  have s2 : (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 = E := by simpa only [s1b.1] using (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 3. substitute the domain of f⁽ᵏ⁾ = E (line 2) into line 1
  exact Eq.subst (motive := (fun t : Set ℝ => t ⊆ (Set.univ : Set ℝ))) s2.symm s1a

end Parley.Tests.Elaborator.AnItemCitedAtADerivative.TheDomainOfASymbolObtained
