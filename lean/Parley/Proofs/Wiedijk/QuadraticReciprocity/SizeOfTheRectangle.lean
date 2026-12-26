module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SProd
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle

lemma size_of_the_rectangle (h : ℤ) (hH1 : 0 < h) (k : ℤ) (hH2 : 0 < k) :
    ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).Finite ∧ (((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).ncard : ℤ) = h * k := by
  -- 1. mun:range-finite
  have s1 : (Set.Icc (1 : ℤ) h : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := h))
  -- 2. mun:range-finite
  have s2 : (Set.Icc (1 : ℤ) k : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := k))
  -- 3. mun:range-size
  have s3 : ((Set.Icc (1 : ℤ) h : Set ℤ).ncard : ℤ) = h := by exact (Parley.Items.Stdlib.Counting.mun_range_size (n := h) (le_of_lt hH1))
  -- 4. mun:range-size
  have s4 : ((Set.Icc (1 : ℤ) k : Set ℤ).ncard : ℤ) = k := by exact (Parley.Items.Stdlib.Counting.mun_range_size (n := k) (le_of_lt hH2))
  -- 5. calculation
  have s5 : (((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).ncard : ℤ) = h * k := by
    calc (((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).ncard : ℤ) = ((Set.Icc (1 : ℤ) h : Set ℤ).ncard : ℤ) * ((Set.Icc (1 : ℤ) k : Set ℤ).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_product (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) k : Set ℤ)) s1 s2)
      _ = h * ((Set.Icc (1 : ℤ) k : Set ℤ).ncard : ℤ) := congrArg (fun t : ℤ => t * ((Set.Icc (1 : ℤ) k : Set ℤ).ncard : ℤ)) s3
      _ = h * k := congrArg (fun t : ℤ => h * t) s4
  -- 6. mun:card-finite m := h·k, from 5
  have s6 : ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).Finite := by exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (m := h * k) (mul_nonneg (le_of_lt hH1) (le_of_lt hH2)) (by (have hyp := congrArg Int.toNat (s5); rw [Int.toNat_natCast] at hyp; rw [← Set.Finite.cast_ncard_eq ((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := s5; rw [h0] at hyp; exact ne_of_lt ((mul_pos (hH1) (hH2) : 0 < h * k)) (by exact_mod_cast hyp)) : ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) : Set (ℤ × ℤ)).Finite)), hyp])))
  -- 7. join 5, 6
  have s7a : ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).Finite := s6
  have s7b : (((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).ncard : ℤ) = h * k := s5
  exact ⟨s7a, s7b⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle
