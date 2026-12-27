module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-function-on-part-of-its-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionOnPartOfItsDomain.AProductOverPartOfADomain

theorem a_product_over_part_of_a_domain (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (M : Set ℤ) (hH2 : M ⊆ X) (hH3 : M.Finite) (g : ℤ → ℤ) (hH4 : Set.MapsTo g X (Set.univ : Set ℤ)) (f : ℤ → ℤ) (hH5 : Set.MapsTo f M (Set.univ : Set ℤ)) (hH6 : ∀ x ∈ M, f x ≡ g x [ZMOD (7 : ℤ)]) :
    (∏ᶠ x ∈ M, (f x : ℤ)) ≡ (∏ᶠ x ∈ M, (g x : ℤ)) [ZMOD (7 : ℤ)] := by
  -- 1. proof
  have s1 : ∀ x ∈ M, True := by
    intro x hK1
    -- 1.1. mun:in-subset, from H2, K1
    have s1_1 : x ∈ X := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := M) (Y := X) (u := x) hH2 hK1)
    -- 1.2. membership, from H4, 1.1
    exact trivial
  -- 2. thm:product-congruent-termwise, from H3, H6, 1
  exact (Parley.Items.Stdlib.Divisibility.thm_product_congruent_termwise (t := f) (u := g) (X := M) hH3 (n := (7 : ℤ)) (by norm_num) hH6)

end Parley.Tests.Elaborator.AFunctionOnPartOfItsDomain.AProductOverPartOfADomain
