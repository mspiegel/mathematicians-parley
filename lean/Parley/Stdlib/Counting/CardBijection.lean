module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting

/-! Written from corpus/stdlib/counting.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Counting.CardBijection

theorem card_bijection {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (Y : Set β) (m : ℤ) (hH3 : 0 ≤ m) (hH4 : X.encard = ((m.toNat : ℕ) : ℕ∞)) (hH5 : ∃ g : α → β, Set.BijOn g X Y) :
    Y.encard = ((m.toNat : ℕ) : ℕ∞) := by
  -- 1. mun:card-finite, from H4
  have s1 : X.Finite := by exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := X) (m := (X.ncard : ℤ)) (Nat.cast_nonneg _) (by rw [Int.toNat_natCast, Set.Finite.cast_ncard_eq ((Set.finite_of_encard_eq_coe hH4 : (X : Set α).Finite))]))
  -- 2. mun:card-equal, from H5, 1
  have s2 : ((X.ncard : ℕ) : ℕ∞) = Y.encard := by exact (Parley.Items.Stdlib.Counting.mun_card_equal (X := X) (Y := Y) s1 hH5)
  -- 3. calculation
  calc Y.encard = ((X.ncard : ℕ) : ℕ∞) := s2.symm
    _ = ((m.toNat : ℕ) : ℕ∞) := by (have h := hH4; simp only [← Set.Finite.cast_ncard_eq ((s1 : (X : Set α).Finite))] at h ⊢; exact_mod_cast h)

end Parley.Stdlib.Counting.CardBijection
