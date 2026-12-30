module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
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
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.PointsInTheStrip
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.TheHalfTurn
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.TheSecondStrip

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityForOddNumbers

theorem reciprocity_for_odd_numbers (p : ℤ) (hH1 : 0 < p) (q : ℤ) (hH2 : 0 < q) (h : ℤ) (hH3 : 0 < h) (k : ℤ) (hH4 : 0 < k) (hH5 : p = 2 * h + 1) (hH6 : q = 2 * k + 1) (hH7 : (Int.gcd q p : ℤ) = 1) :
    ((-1) ^ {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (q * x % p) > p}.ncard * (-1) ^ {x ∈ (Set.Icc (1 : ℤ) k : Set ℤ) | 2 * (p * x % q) > q}.ncard : ℤ) = (-1) ^ (h * k).toNat := by
  set! S : ℤ := ({x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (q * x % p) > p}.ncard : ℤ) with hD1
  set! T : ℤ := ({x ∈ (Set.Icc (1 : ℤ) k : Set ℤ) | 2 * (p * x % q) > q}.ncard : ℤ) with hD2
  set! v : ℤ × ℤ → ℤ := fun z : ℤ × ℤ => q * z.1 - p * z.2 with hD3
  set! L : Set (ℤ × ℤ) := {z ∈ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) | v z < 0} with hD4
  have hD4_finite : L.Finite := by rw [hD4]; exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (fun _ hyp => hyp.1)
  set! A : Set (ℤ × ℤ) := {z ∈ L | -p < 2 * v z} with hD5
  have hD5_finite : A.Finite := by rw [hD5]; exact (hD4_finite).subset (fun _ hyp => hyp.1)
  set! U : Set (ℤ × ℤ) := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) \ L with hD6
  have hD6_finite : U.Finite := by rw [hD6]; exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (fun _ hyp => hyp.1)
  set! B : Set (ℤ × ℤ) := {z ∈ U | 2 * v z < q} with hD7
  have hD7_finite : B.Finite := by rw [hD7]; exact (hD6_finite).subset (fun _ hyp => hyp.1)
  set! w : ℤ × ℤ → ℤ := fun z : ℤ × ℤ => p * z.1 - q * z.2 with hD8
  set! M : Set (ℤ × ℤ) := {z ∈ (Set.Icc (1 : ℤ) k : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) h : Set ℤ) | w z < 0} with hD9
  have hD9_finite : M.Finite := by rw [hD9]; exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (fun _ hyp => hyp.1)
  set! C : Set (ℤ × ℤ) := {z ∈ M | -q < 2 * w z} with hD10
  have hD10_finite : C.Finite := by rw [hD10]; exact (hD9_finite).subset (fun _ hyp => hyp.1)
  set! J : Set ℤ := {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (q * x % p) > p} with hD11
  have hD11_finite : J.Finite := by rw [hD11]; exact (Set.finite_Icc _ _).subset (fun _ hyp => hyp.1)
  set! K : Set ℤ := {x ∈ (Set.Icc (1 : ℤ) k : Set ℤ) | 2 * (p * x % q) > q} with hD12
  have hD12_finite : K.Finite := by rw [hD12]; exact (Set.finite_Icc _ _).subset (fun _ hyp => hyp.1)
  -- 1. thm:points-in-the-strip, from D3, D4, D5, D11, H5, H6
  have s1 : (A.ncard : ℤ) = (J.ncard : ℤ) := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.PointsInTheStrip.points_in_the_strip (p := p) hH1 (q := q) hH2 (h := h) hH3 (k := k) hH4 hH5 hH6 (v := (fun z : ℤ × ℤ => q * z.1 - p * z.2)) (fun _ _ _ _ => rfl))
  -- 2. calculation
  have s2 : (A.ncard : ℤ) = S := by
    calc (A.ncard : ℤ) = (J.ncard : ℤ) := s1
      _ = ({x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (q * x % p) > p}.ncard : ℤ) := by simp (disch := omega) only [hD11]
      _ = S := by simp (disch := omega) only [hD1]
  -- 3. thm:the-second-strip, from D3, D4, D6, D7, D8, D9, D10, H5, H7
  have s3 : (B.ncard : ℤ) = (C.ncard : ℤ) := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.TheSecondStrip.the_second_strip (p := p) hH1 (q := q) hH2 (h := h) hH3 (k := k) hH4 hH5 hH7 (v := (fun z : ℤ × ℤ => q * z.1 - p * z.2)) (fun _ _ _ _ => rfl) (w := (fun z : ℤ × ℤ => p * z.1 - q * z.2)) (fun _ _ _ _ => rfl))
  -- 4. thm:points-in-the-strip p := q, q := p, h := k, k := h, from D8, D9, D10, D12, H5, H6
  have s4 : (C.ncard : ℤ) = (K.ncard : ℤ) := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.PointsInTheStrip.points_in_the_strip (p := q) hH2 (q := p) hH1 (h := k) hH4 (k := h) hH3 hH6 hH5 (v := (fun z : ℤ × ℤ => p * z.1 - q * z.2)) (fun _ _ _ _ => rfl))
  -- 5. calculation
  have s5 : (B.ncard : ℤ) = T := by
    calc (B.ncard : ℤ) = (C.ncard : ℤ) := s3
      _ = (K.ncard : ℤ) := s4
      _ = ({x ∈ (Set.Icc (1 : ℤ) k : Set ℤ) | 2 * (p * x % q) > q}.ncard : ℤ) := by simp (disch := omega) only [hD12]
      _ = T := by simp (disch := omega) only [hD2]
  -- 6. thm:the-half-turn, from D3, D4, D5, D6, D7, H5, H6
  have s6 : ((L \ A).ncard : ℤ) = ((U \ B).ncard : ℤ) := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.TheHalfTurn.the_half_turn (p := p) hH1 (q := q) hH2 (h := h) hH3 (k := k) hH4 hH5 hH6 (v := (fun z : ℤ × ℤ => q * z.1 - p * z.2)) (fun _ _ _ _ => rfl))
  -- 7. lem:size-of-the-rectangle
  have s7a : ((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).Finite := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle.size_of_the_rectangle (h := h) hH3 (k := k) hH4).1
  have s7b : (((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).ncard : ℤ) = h * k := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SizeOfTheRectangle.size_of_the_rectangle (h := h) hH3 (k := k) hH4).2
  -- 8. mun:set-builder-subset, from D4
  have s8 : L ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => v z < 0)) (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)))
  -- 9. mun:set-builder-subset, from D5
  have s9 : A ⊆ L := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => -p < 2 * v z)) (X := L))
  -- 10. mun:difference-subset, from D6
  have s10 : U ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := L))
  -- 11. mun:set-builder-subset, from D7
  have s11 : B ⊆ U := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun z : ℤ × ℤ => 2 * v z < q)) (X := U))
  -- 12. mun:finite-part, from 7, 8
  have s12 : L.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := L) s7a s8)
  -- 13. mun:finite-part, from 7, 10
  have s13 : U.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := U) s7a s10)
  -- 14. mun:finite-part, from 9, 12
  have s14 : A.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := L) (Y := A) s12 s9)
  -- 15. mun:finite-part, from 11, 13
  have s15 : B.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := U) (Y := B) s13 s11)
  -- 16. mun:finite-part, from 12
  have r2799_1 : L \ A ⊆ L := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := L) (Y := A))
  have s16 : (L \ A).Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := L) (Y := L \ A) s12 r2799_1)
  -- 17. mun:card-nat0, from 12
  have s17 : 0 ≤ (L.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := L) s12)
  -- 18. mun:card-nat0, from 14
  have s18 : 0 ≤ (A.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := A) s14)
  -- 19. mun:card-nat0, from 15
  have s19 : 0 ≤ (B.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := B) s15)
  -- 20. mun:card-nat0, from 16
  have s20 : 0 ≤ ((L \ A).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := L \ A) s16)
  -- 21. substitute |A| = S (line 2) into line 18
  have s21 : 0 ≤ S := Eq.subst (motive := (fun t : ℤ => 0 ≤ t)) s2 s18
  -- 22. substitute |B| = T (line 5) into line 19
  have s22 : 0 ≤ T := Eq.subst (motive := (fun t : ℤ => 0 ≤ t)) s5 s19
  -- 23. calculation
  have s23 : (U.ncard : ℤ) = h * k - (L.ncard : ℤ) := by
    calc (U.ncard : ℤ) = (((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ) \ L).ncard : ℤ) := by simp (disch := omega) only [hD6]
      _ = (((Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)).ncard : ℤ) - (L.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_difference (X := (Set.Icc (1 : ℤ) h : Set ℤ) ×ˢ (Set.Icc (1 : ℤ) k : Set ℤ)) (Y := L) s7a s8)
      _ = h * k - (L.ncard : ℤ) := congrArg (fun t : ℤ => t - (L.ncard : ℤ)) s7b
  -- 24. calculation
  have s24 : ((L \ A).ncard : ℤ) = (L.ncard : ℤ) - S := by
    calc ((L \ A).ncard : ℤ) = (L.ncard : ℤ) - (A.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_difference (X := L) (Y := A) s12 s9)
      _ = (L.ncard : ℤ) - S := congrArg (fun t : ℤ => (L.ncard : ℤ) - t) s2
  -- 25. calculation
  have s25 : ((L \ A).ncard : ℤ) = (U.ncard : ℤ) - T := by
    calc ((L \ A).ncard : ℤ) = ((U \ B).ncard : ℤ) := s6
      _ = (U.ncard : ℤ) - (B.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_difference (X := U) (Y := B) s13 s11)
      _ = (U.ncard : ℤ) - T := congrArg (fun t : ℤ => (U.ncard : ℤ) - t) s5
  -- 26. calculation
  have s26 : h * k = S + T + 2 * ((L \ A).ncard : ℤ) := by
    calc h * k = S + T + ((L.ncard : ℤ) - S) + (h * k - (L.ncard : ℤ) - T) := by ring1
      _ = S + T + ((L \ A).ncard : ℤ) + (h * k - (L.ncard : ℤ) - T) := congrArg (fun t : ℤ => S + T + t + (h * k - (L.ncard : ℤ) - T)) s24.symm
      _ = S + T + ((L \ A).ncard : ℤ) + ((U.ncard : ℤ) - T) := congrArg (fun t : ℤ => S + T + ((L \ A).ncard : ℤ) + (t - T)) s23.symm
      _ = S + T + ((L \ A).ncard : ℤ) + ((L \ A).ncard : ℤ) := congrArg (fun t : ℤ => S + T + ((L \ A).ncard : ℤ) + t) s25.symm
      _ = S + T + 2 * ((L \ A).ncard : ℤ) := by ring1
  -- 27. mun:minus-one-even-power, from 20
  have s27 : ((-1) ^ (2 * (L \ A).ncard) : ℤ) = 1 := by
    have hI : ((-1) ^ (2 * (L \ A).ncard) : ℤ) = 1 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_minus_one_even_power (n := ((L \ A).ncard : ℤ))))
    exact hI
  -- 28. mun:power-integer, from 21
  -- 29. mun:power-integer, from 22
  -- 30. mun:exponent-sum, from 21, 22
  have s30 : ((-1) ^ (S + T).toNat : ℤ) = (-1) ^ S.toNat * (-1) ^ T.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := (-1 : ℤ)) (m := S) s21 (n := T) s22)
  -- 31. calculation
  have s31 : ((-1) ^ S.toNat * (-1) ^ T.toNat : ℤ) = (-1) ^ (h * k).toNat := by
    calc ((-1) ^ S.toNat * (-1) ^ T.toNat : ℤ) = (-1) ^ S.toNat * (-1) ^ T.toNat * 1 := by
          refine (show ((-1) ^ S.toNat * (-1) ^ T.toNat : ℤ) = (-1) ^ S.toNat * (-1) ^ T.toNat * 1 ↔ ((-1) ^ S.toNat * (-1) ^ T.toNat : ℤ) = (-1) ^ S.toNat * (-1) ^ T.toNat by simp only [mul_one]).mpr ?_
          ring1
      _ = (-1) ^ S.toNat * (-1) ^ T.toNat * (-1) ^ (2 * (L \ A).ncard) := congrArg (fun t : ℤ => (-1) ^ S.toNat * (-1) ^ T.toNat * t) s27.symm
      _ = (-1) ^ (S + T).toNat * (-1) ^ (2 * (L \ A).ncard) := congrArg (fun t : ℤ => t * (-1) ^ (2 * (L \ A).ncard)) s30.symm
      _ = (-1) ^ (S + T + 2 * ((L \ A).ncard : ℤ)).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := (-1 : ℤ)) (m := S + T) (add_nonneg (s21) (s22)) (n := 2 * ((L \ A).ncard : ℤ)) (mul_nonneg (by norm_num) (s20))).symm
      _ = (-1) ^ (h * k).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ t.toNat) : ℤ)) s26.symm; push_cast at hyp ⊢; exact_mod_cast hyp)
  rw [hD1, hD2] at s31; exact_mod_cast s31

end Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityForOddNumbers
