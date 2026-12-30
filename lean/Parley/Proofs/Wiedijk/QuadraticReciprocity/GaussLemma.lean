module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentSigns
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.EulerCriterionNotSquare
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.EulerCriterionSquare
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.PowerOfMinusOne
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SignedMultiples
public import Parley.Proofs.Wiedijk.Wilson.CoprimeBelowPrime

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.GaussLemma

theorem gauss_lemma (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (h : ℤ) (hH3 : 0 < h) (hH4 : p = 2 * h + 1) (a : ℤ) (hH6 : ¬ p ∣ a) :
    jacobiSym a p.toNat = (-1) ^ {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % p) > p}.ncard := by
  set! N : ℤ := ({x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % p) > p}.ncard : ℤ) with hD1
  -- 1. mun:prime-coprime, from H2, H6
  have s1 : (Int.gcd p a : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_prime_coprime (p := p) hH1 hH2 (a := a) hH6)
  -- 2. calculation
  have s2 : (Int.gcd a p : ℤ) = 1 := by
    calc (Int.gcd a p : ℤ) = (Int.gcd p a : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := a) (b := p))
      _ = 1 := s1
  -- 3. thm:signed-multiples n := p, from D1, H4, 2
  have s3 : a ^ h.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) ≡ (-1) ^ N.toNat * (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) [ZMOD p] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SignedMultiples.signed_multiples (n := p) hH1 (h := h) hH3 hH4 (a := a) s2)
  -- 4. mun:range-finite
  have s4 : (Set.Icc (1 : ℤ) h : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := h))
  -- 5. mun:range-in-integers
  have s5 : (Set.Icc (1 : ℤ) h : Set ℤ) ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_in_integers (a := (1 : ℤ)) (b := h))
  -- 6. inequalities, from H3
  have s6 : h < 2 * h + 1 := by linarith only [hH3]
  -- 7. substitute p = 2·h + 1 (H4) into line 6
  have s7 : h < p := Eq.subst (motive := (fun t : ℤ => h < t)) hH4.symm s6
  -- 8. proof
  have s8 : ∀ y : ℤ, y ∈ Finset.Icc 1 h → (Int.gcd y p : ℤ) = 1 := by
    intro y hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 8.1. calculation
    have s8_1 : y < p := by
      calc y ≤ h := (Finset.mem_Icc.mp hK1).2
        _ < p := s7
    -- 8.2. lem:coprime-below-prime, from H2, 8.1
    exact (Parley.Proofs.Wiedijk.Wilson.CoprimeBelowPrime.coprime_below_prime (p := p) hH1 hH2 (a := y) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hK1).1) s8_1)
  -- 9. thm:product-coprime, from 4, 5, 8
  have s9 : (Int.gcd (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) p : ℤ) = 1 := by
    have hI : (Int.gcd (∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) p : ℤ) = 1 := by (have hyp := ((Parley.Items.Stdlib.Divisibility.thm_product_coprime (X := (Set.Icc (1 : ℤ) h : Set ℤ)) s5 s4 (n := p) hH1 (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s8))); simp only [LeanBridges.Sums.finprod_Icc] at hyp; exact hyp)
    exact hI
  -- 10. mun:product-integer, from 4, 5
  -- 11. mun:set-builder-subset
  have s11 : {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % p) > p} ⊆ (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun x : ℤ => 2 * (a * x % p) > p)) (X := (Set.Icc (1 : ℤ) h : Set ℤ)))
  -- 12. mun:finite-part, from 4, 11
  have s12 : {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % p) > p}.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % p) > p}) s4 s11)
  -- 13. mun:card-nat0, from 12
  have s13 : 0 ≤ ({x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % p) > p}.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := {x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (a * x % p) > p}) s12)
  -- 14. substitute N = |{x ∈ {1, …, h} : 2·((a·x) mod p) > p}| (D1) into line 13
  have s14 : 0 ≤ N := Eq.subst (motive := (fun t : ℤ => 0 ≤ t)) hD1.symm s13
  -- 15. thm:congruent-cancel, from 3, 9, 10, 14
  have s15 : a ^ h.toNat ≡ ((-1) ^ N.toNat : ℤ) [ZMOD p] := by exact (Parley.Items.Stdlib.Divisibility.thm_congruent_cancel (x := a ^ h.toNat) (y := ((-1) ^ N.toNat : ℤ)) (c := ∏ x ∈ Finset.Icc (1 : ℤ) h, (x : ℤ)) (n := p) hH1 s3 s9)
  -- 16. lem:power-of-minus-one, from 14
  have s16 : ((-1) ^ N.toNat : ℤ) = 1 ∨ ((-1) ^ N.toNat : ℤ) = -1 := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.PowerOfMinusOne.power_of_minus_one (N := N) s14)
  -- 17. inequalities
  have s17 : 2 ≤ 2 * h := by linarith only [hH3]
  -- 18. inequalities, from 17
  have s18 : 2 < 2 * h + 1 := by linarith only [s17]
  -- 19. substitute p = 2·h + 1 (H4) into line 18
  have s19 : 2 < p := Eq.subst (motive := (fun t : ℤ => 2 < t)) hH4.symm s18
  -- 20. inequalities
  have s20 : p ≠ 2 := ne_of_gt (by linarith only [s19])
  -- 21. mun:legendre-symbol-sign, from H2, H6
  have s21 : jacobiSym a p.toNat = 1 ∨ jacobiSym a p.toNat = -1 := by exact (Parley.Items.Stdlib.Divisibility.mun_legendre_symbol_sign (p := p) hH1 hH2 (a := a) hH6)
  -- 22. mun:power-integer, from 14
  -- 23. cases, from 21
  have s23 : jacobiSym a p.toNat = (-1) ^ N.toNat := by
    rcases s21 with hC1 | hC2
    · skip
      -- 23.1. def:legendre-symbol, from C1, H2, H6, 20
      have s23_1 : ∃ b : ℤ, b ^ 2 ≡ a [ZMOD p] := by exact ((Parley.Items.Stdlib.Divisibility.def_legendre_symbol (p := p) hH1 hH2 s20 (a := a) hH6)).mp hC1
      -- 23.2. thm:euler-criterion-square, from H2, H4, H6, 23.1
      have s23_2 : a ^ h.toNat ≡ (1 : ℤ) [ZMOD p] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.EulerCriterionSquare.euler_criterion_square (p := p) hH1 hH2 (h := h) hH3 hH4 (a := a) hH6 s23_1)
      -- 23.3. calculation
      have s23_3 : (1 : ℤ) ≡ ((-1) ^ N.toNat : ℤ) [ZMOD p] := by
        calc (1 : ℤ) ≡ a ^ h.toNat [ZMOD p] := s23_2.symm
          _ ≡ (-1) ^ N.toNat [ZMOD p] := s15
      -- 23.4. lem:congruent-signs u := 1, v := (−1)^N, from 16, 19, 22, 23.3
      have s23_4 : (1 : ℤ) = (-1) ^ N.toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentSigns.congruent_signs (n := p) hH1 s19 (u := (1 : ℤ)) (Or.inl (by norm_num)) (v := ((-1) ^ N.toNat : ℤ)) s16 s23_3)
      -- 23.5. calculation
      calc jacobiSym a p.toNat = 1 := hC1
        _ = (-1) ^ N.toNat := s23_4
    · skip
      -- 23.6. contradiction
      have s23_6 : ¬ (∃ b : ℤ, b ^ 2 ≡ a [ZMOD p]) := by
        intro hS1
        -- 23.6.1. def:legendre-symbol, from H2, H6, S1, 20
        have s23_6_1 : jacobiSym a p.toNat = 1 := ((Parley.Items.Stdlib.Divisibility.def_legendre_symbol (p := p) hH1 hH2 s20 (a := a) hH6)).mpr hS1
        -- 23.6.2. substitute (a | p) = −1 (C2) into line 23.6.1
        have s23_6_2 : (-1 : ℤ) = 1 := by (have hyp := Eq.subst (motive := (fun t : ℤ => t = 1)) hC2 s23_6_1; revert hyp; norm_num)
        exact absurd s23_6_2 (by norm_num)
      -- 23.7. thm:euler-criterion-not-square, from H2, H4, H6, 23.6
      have s23_7 : a ^ h.toNat ≡ (-1 : ℤ) [ZMOD p] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.EulerCriterionNotSquare.euler_criterion_not_square (p := p) hH1 hH2 (h := h) hH3 hH4 (a := a) hH6 s23_6)
      -- 23.8. calculation
      have s23_8 : (-1 : ℤ) ≡ ((-1) ^ N.toNat : ℤ) [ZMOD p] := by
        calc (-1 : ℤ) ≡ a ^ h.toNat [ZMOD p] := s23_7.symm
          _ ≡ (-1) ^ N.toNat [ZMOD p] := s15
      -- 23.9. lem:congruent-signs u := −1, v := (−1)^N, from 16, 19, 22, 23.8
      have s23_9 : (-1 : ℤ) = (-1) ^ N.toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentSigns.congruent_signs (n := p) hH1 s19 (u := (-1 : ℤ)) (Or.inr (by norm_num)) (v := ((-1) ^ N.toNat : ℤ)) s16 s23_8)
      -- 23.10. calculation
      calc jacobiSym a p.toNat = -1 := hC2
        _ = (-1) ^ N.toNat := s23_9
  rw [hD1] at s23; exact_mod_cast s23

end Parley.Proofs.Wiedijk.QuadraticReciprocity.GaussLemma
