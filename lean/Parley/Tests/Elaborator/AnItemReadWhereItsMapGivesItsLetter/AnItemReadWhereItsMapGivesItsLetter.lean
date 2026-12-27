module

public import Sums
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/an-item-read-where-its-map-gives-its-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnItemReadWhereItsMapGivesItsLetter.AnItemReadWhereItsMapGivesItsLetter

theorem an_item_read_where_its_map_gives_its_letter (n : ℤ) (hH1 : 0 < n) (r : ℤ → ℤ) (hD1 : ∀ k : ℤ, 0 ≤ k → r k = n - k) (hH2 : Set.MapsTo r (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (0 : ℤ) n : Set ℤ) ∧ Set.InjOn r (Set.Icc (0 : ℤ) n : Set ℤ) ∧ Set.SurjOn r (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (0 : ℤ) n : Set ℤ)) (hH3 : (Set.Icc (0 : ℤ) n : Set ℤ).Finite) :
    (∏ z ∈ Finset.Icc (0 : ℤ) n, (z : ℤ)) = (∏ k ∈ Finset.Icc (0 : ℤ) n, (n - k : ℤ)) := by
  -- 1. mun:product-reindex t := (z ∈ {0, …, n} ↦ z), g := r, from D1, H2, H3
  have e1 : ∀ k ∈ Finset.Icc (0 : ℤ) n, r k = n - k := fun k hyp => hD1 k (by simp only [Finset.mem_Icc] at hyp ⊢; omega)
  (have hyp := (Parley.Items.Stdlib.Sums.mun_product_reindex (t := (fun z : ℤ => z)) (Y := (Set.Icc (0 : ℤ) n : Set ℤ)) (Z := (Set.Icc (0 : ℤ) n : Set ℤ)) (g := r) hH3 hH2); simp only [LeanBridges.Sums.finprod_Icc, LeanBridges.Sums.finsum_Icc] at hyp; simp +contextual only [e1] at hyp; exact_mod_cast hyp)

end Parley.Tests.Elaborator.AnItemReadWhereItsMapGivesItsLetter.AnItemReadWhereItsMapGivesItsLetter
