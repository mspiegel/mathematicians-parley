module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/counting.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Counting.CardNonempty

theorem card_nonempty {α : Type*} [Nonempty α] (X : Set α) (k : ℤ) (hH2 : 0 ≤ k) (hH3 : (X.ncard : ℤ) = k + 1) :
    (∃ a ∈ X, True) := by
  -- 1. inequalities, from H2
  have s1 : 0 < k + 1 := by linarith only [hH2]
  -- 2. substitute |X| = k + 1 (H3) into line 1
  have s2 : 0 < (X.ncard : ℤ) := Eq.subst (motive := (fun t : ℤ => 0 < t)) hH3.symm s1
  -- 3. mun:card-positive, from 2
  have s3 : ¬ X = ∅ := by exact (Parley.Items.Stdlib.Counting.mun_card_positive (X := X) (by (have hyp := s2; rw [← Set.Finite.cast_ncard_eq ((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := hH3; rw [h0] at hyp; exact ne_of_lt ((by linarith only [hH2] : 0 < k + 1)) (by exact_mod_cast hyp)) : (X : Set α).Finite))]; exact_mod_cast hyp)))
  -- 4. mun:nonempty-member Y := X, from 3
  exact (Parley.Items.Stdlib.Sets.mun_nonempty_member (Y := X) s3)

end Parley.Stdlib.Counting.CardNonempty
