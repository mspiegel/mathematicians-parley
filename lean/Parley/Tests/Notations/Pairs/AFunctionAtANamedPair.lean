module

public import Mathlib.Basic.SProd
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sets

/-! Written from tests/notations/pairs.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Pairs.AFunctionAtANamedPair

theorem a_function_at_a_named_pair (f : ℤ × ℤ → ℤ) (hH1 : Set.MapsTo f ((Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℤ)) (Set.univ : Set ℤ)) (hH2 : ∀ z ∈ (Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℤ), f z = 3) :
    f ((1 : ℤ), (2 : ℤ)) = 3 := by
  -- 1. instantiate z := (1, 2) in H2
  have r53_1 : ((1 : ℤ), (2 : ℤ)) ∈ (Set.univ : Set ℤ) ×ˢ (Set.univ : Set ℤ) := ((Parley.Items.Stdlib.Sets.mun_pair_in_product (X := (Set.univ : Set ℤ)) (Y := (Set.univ : Set ℤ)) (a := (1 : ℤ)) (b := (2 : ℤ)))).mpr ⟨Set.mem_univ _, Set.mem_univ _⟩
  exact (hH2 ((1 : ℤ), (2 : ℤ)) r53_1)

end Parley.Tests.Notations.Pairs.AFunctionAtANamedPair
