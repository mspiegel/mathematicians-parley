module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting

/-! Written from tests/elaborator/a-letter-named-h.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetterNamedH.ALetterNamedH

theorem a_letter_named_h (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (h : ℤ) (hH2 : 0 < h) (k : ℤ) (hH3 : 0 < k) (hH4 : (X.ncard : ℤ) = h * k) :
    X.Finite := by
  -- 1. mun:card-finite m := h·k, from H4
  exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := X) (m := h * k) (mul_nonneg (le_of_lt hH2) (le_of_lt hH3)) (by (have hyp := congrArg Int.toNat (hH4); rw [Int.toNat_natCast] at hyp; rw [← Set.Finite.cast_ncard_eq ((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := hH4; rw [h0] at hyp; exact ne_of_lt ((mul_pos (hH2) (hH3) : 0 < h * k)) (by exact_mod_cast hyp)) : (X : Set ℤ).Finite)), hyp])))

end Parley.Tests.Elaborator.ALetterNamedH.ALetterNamedH
