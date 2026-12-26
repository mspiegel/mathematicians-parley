module

public import Counting
public import PowerTactics
public import Sums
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
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.DivisibilityByThree.CongruentTimes
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.PairedProductTo
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimePowerOne
public import Parley.Proofs.Wiedijk.Wilson.CoprimeBelowPrime
public import Parley.Proofs.Wiedijk.Wilson.Wilson

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.EulerCriterionNotSquare

theorem euler_criterion_not_square (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (h : ℤ) (hH3 : 0 < h) (hH4 : p = 2 * h + 1) (a : ℤ) (hH6 : ¬ p ∣ a) (hH7 : ¬ (∃ b : ℤ, b ^ 2 ≡ a [ZMOD p])) :
    a ^ h.toNat ≡ (-1 : ℤ) [ZMOD p] := by
  -- 1. def:prime, from H2
  have s1 : p > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := p) hH1)).mp hH2).1
  -- 2. mun:integer-step m := 1, n := p, from 1
  have s2 : 1 + 1 ≤ p := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (1 : ℤ)) (n := p) s1)
  -- 3. inequalities
  have s3 : 0 ≤ p - 2 := by linarith only [s2]
  -- 4. mun:nat0-as-int, from 3
  have s4 : 0 ≤ p - 2 := by
    have hI : 0 ≤ p - 2 := by (have hyp := (((Parley.Items.Stdlib.Numbers.mun_nat0_as_int (n := p - 2))).mpr ⟨⟨_, rfl⟩, s3⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
    exact hI
  -- 5. mun:nat-minus-one n := p
  have s5 : 0 ≤ p - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := p) hH1)
  set f : ℤ → ℤ := fun x : ℤ => a * x ^ (p - 2).toNat % p with hD1
  -- 6. mun:range-inside
  have r490_1 : p - 1 ≤ p - 1 := by linarith
  have s6 : (Set.Icc (1 : ℤ) (p - 1) : Set ℤ) ⊆ (Set.Icc (0 : ℤ) (p - 1) : Set ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_inside (a := (1 : ℤ)) (b := p - 1) (c := (0 : ℤ)) (d := p - 1) (by norm_num) r490_1)
  -- 7. proof
  have s7 : ∀ x : ℤ, x ∈ Finset.Icc 1 (p - 1) → ¬ p ∣ x := by
    intro x hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 7.1. mun:below-not-divisible n := p
    have r498_1 : x < p := by linarith only [(Finset.mem_Icc.mp hK1).2]
    exact (Parley.Items.Stdlib.Divisibility.mun_below_not_divisible (n := p) hH1 (x := x) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hK1).1) r498_1)
  -- 8. proof
  have s8 : ∀ x : ℤ, x ∈ Finset.Icc 1 (p - 1) → f x ∈ Finset.Icc (0 : ℤ) (p - 1) := by
    intro x hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 8.1. membership
    have r506_1 : 0 ≤ p - 2 := by exact s4
    -- 8.2. mun:mod-less, from 8.1
    have s8_2 : a * x ^ (p - 2).toNat % p < p := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_less (a := a * x ^ (p - 2).toNat) (b := p) hH1)
    -- 8.3. mun:range-from-bounds, from 8.2
    have r513_1 : 0 ≤ p - 2 := by exact s4
    have s8_3 : a * x ^ (p - 2).toNat % p ∈ Finset.Icc (0 : ℤ) (p - 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_from_bounds (m := p) hH1 (x := a * x ^ (p - 2).toNat % p) (Int.emod_nonneg _ (ne_of_gt (hH1))) s8_2)
    -- 8.4. D1, from K2
    have s8_4 : f x = a * x ^ (p - 2).toNat % p := by simp (disch := omega) only [hD1]
    -- 8.5. substitute f(x) = (a·xᵖ⁻²) mod p (line 8.4) into line 8.3
    exact Eq.subst (motive := (fun t : ℤ => t ∈ Finset.Icc (0 : ℤ) (p - 1))) s8_4.symm s8_3
  -- 9. proof
  -- what this block shows, Lean's types give
  -- 10. proof
  have s10 : ∀ x : ℤ, x ∈ Finset.Icc 1 (p - 1) → x * f x ≡ a [ZMOD p] := by
    intro x hK4
    have hK4_bounds := Finset.mem_Icc.mp hK4
    -- 10.1. lem:prime-power-one, from H2, 7
    have s10_1 : x ^ (p - 1).toNat ≡ (1 : ℤ) [ZMOD p] := parley_witness_at (Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimePowerOne.prime_power_one (p := p) hH1 hH2 (a := x) (s7 x hK4)) _ (by simp only [parley_zpow_toNat (n := p - 1) (h := s5)]; norm_cast)
    -- 10.2. mun:exponent-step m := p − 2, from 4
    have s10_2 : x ^ (p - 2 + 1).toNat = x ^ (p - 2).toNat * x := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := x) (m := p - 2) s4)
    -- 10.3. substitute
    have s10_3 : x ^ (p - 1).toNat = x ^ (p - 2).toNat * x := by
      have c1 : p - 2 + 1 = p - 1 := by ring1
      have row1 : x ^ (p - 1).toNat = x ^ (p - 2).toNat * x := Eq.subst (motive := (fun t : ℤ => x ^ t.toNat = x ^ (p - 2).toNat * x)) c1 s10_2
      exact row1
    -- 10.4. mun:mod-congruent x := a·xᵖ⁻², n := p
    have r546_1 : 0 ≤ p - 2 := by exact s4
    have s10_4 : a * x ^ (p - 2).toNat ≡ a * x ^ (p - 2).toNat % p [ZMOD p] := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_congruent (x := a * x ^ (p - 2).toNat) (n := p) hH1)
    -- 10.5. D1, from K4
    have s10_5 : f x = a * x ^ (p - 2).toNat % p := by simp (disch := omega) only [hD1]
    -- 10.6. substitute f(x) = (a·xᵖ⁻²) mod p (line 10.5) into line 10.4
    have r553_1 : 0 ≤ p - 2 := by exact s4
    have s10_6 : a * x ^ (p - 2).toNat ≡ f x [ZMOD p] := Eq.subst (motive := (fun t : ℤ => a * x ^ (p - 2).toNat ≡ t [ZMOD p])) s10_5.symm s10_4
    -- 10.7. thm:congruent-times c := x, from 9, 10.6
    have r557_1 : 0 ≤ p - 2 := by exact s4
    have s10_7 : a * x ^ (p - 2).toNat * x ≡ f x * x [ZMOD p] := by exact (Parley.Proofs.Wiedijk.DivisibilityByThree.CongruentTimes.congruent_times (a := a * x ^ (p - 2).toNat) (b := f x) (c := x) (n := p) hH1 s10_6)
    -- 10.8. algebra, from 10.3
    have r561_1 : 0 ≤ p - 2 := by exact s4
    have s10_8 : a * x ^ (p - 2).toNat * x = x ^ (p - 1).toNat * a := by linear_combination (-a) * s10_3
    -- 10.9. substitute
    have r565_2 : 0 ≤ p - 2 := by exact s4
    have s10_9 : x ^ (p - 1).toNat * a ≡ x * f x [ZMOD p] := by
      have c1 : a * x ^ (p - 2).toNat * x = x ^ (p - 1).toNat * a := congrArg (fun t : ℤ => t) s10_8
      have row1 : x ^ (p - 1).toNat * a ≡ f x * x [ZMOD p] := Eq.subst (motive := (fun t : ℤ => t ≡ f x * x [ZMOD p])) c1 s10_7
      have c2 : f x * x = x * f x := by ring1
      have row2 : x ^ (p - 1).toNat * a ≡ x * f x [ZMOD p] := Eq.subst (motive := (fun t : ℤ => x ^ (p - 1).toNat * a ≡ t [ZMOD p])) c2 row1
      exact row2
    -- 10.10. thm:congruent-times b := 1, c := a, from 10.1
    have r573_1 : 0 ≤ p - 1 := by exact s5
    have s10_10 : x ^ (p - 1).toNat * a ≡ a [ZMOD p] := by simpa only [one_mul] using (Parley.Proofs.Wiedijk.DivisibilityByThree.CongruentTimes.congruent_times (a := x ^ (p - 1).toNat) (b := (1 : ℤ)) (c := a) (n := p) hH1 s10_1)
    -- 10.11. calculation
    have r577_2 : 0 ≤ p - 1 := by exact s5
    calc x * f x ≡ x ^ (p - 1).toNat * a [ZMOD p] := s10_9.symm
      _ ≡ a [ZMOD p] := s10_10
  -- 11. proof
  have s11 : ∀ x : ℤ, x ∈ Finset.Icc 1 (p - 1) → f x ∈ Finset.Icc (1 : ℤ) (p - 1) := by
    intro x hK5
    have hK5_bounds := Finset.mem_Icc.mp hK5
    -- 11.1. contradiction
    have s11_1 : f x ≠ 0 := by
      intro hS1
      -- 11.1.1. substitute f(x) = 0 (S1) into line 10
      have s11_1_1 : x * 0 ≡ a [ZMOD p] := Eq.subst (motive := (fun t : ℤ => x * t ≡ a [ZMOD p])) hS1 (s10 x hK5)
      -- 11.1.2. mun:divides-multiple e := p, a := p, x := 0
      have r596_1 : p ∣ p := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := p))
      have s11_1_2 : p ∣ p * 0 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := p) (x := (0 : ℤ)) r596_1)
      -- 11.1.3. substitute
      have s11_1_3 : p ∣ x * 0 := by
        have c1 : p * 0 = 0 := by ring1
        have row1 : p ∣ (0 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s11_1_2; push_cast at hyp ⊢; exact_mod_cast hyp)
        have c2 : 0 = x * 0 := by ring1
        have row2 : p ∣ x * 0 := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c2 row1
        exact row2
      -- 11.1.4. mun:congruent-divides, from 11.1.1, 11.1.3
      have s11_1_4 : p ∣ a := by exact ((Parley.Items.Stdlib.Divisibility.mun_congruent_divides (m := p) (a := x * 0) (b := a) s11_1_1)).mp s11_1_3
      exact hH6 s11_1_4
    -- 11.2. mun:nat0-nonzero, from 8, 11.1
    have s11_2 : 0 < f x := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_nonzero (m := f x) (le_trans (by norm_num) (Finset.mem_Icc.mp (s8 x hK5)).1) s11_1)
    -- 11.3. def:range-between k := f(x), a := 1, b := p − 1, from 8, 11.2
    exact ((Parley.Items.Stdlib.Sums.def_range_between (k := f x) (a := (1 : ℤ)) (b := p - 1))).mpr ⟨s11_2, (Finset.mem_Icc.mp (s8 x hK5)).2⟩
  -- 12. proof
  have s12 : ∀ x : ℤ, x ∈ Finset.Icc 1 (p - 1) → f x ≠ x := by
    intro x hK6
    have hK6_bounds := Finset.mem_Icc.mp hK6
    intro hS2
    -- 12.1. substitute f(x) = x (S2) into line 10
    have s12_1 : x * x ≡ a [ZMOD p] := Eq.subst (motive := (fun t : ℤ => x * t ≡ a [ZMOD p])) hS2 (s10 x hK6)
    -- 12.2. substitute
    have s12_2 : x ^ 2 ≡ a [ZMOD p] := by
      have c1 : x * x = x ^ 2 := by ring1
      have row1 : x ^ 2 ≡ a [ZMOD p] := Eq.subst (motive := (fun t : ℤ => t ≡ a [ZMOD p])) c1 s12_1
      exact row1
    -- 12.3. exhibit, from 12.2
    have s12_3 : ∃ b : ℤ, b ^ 2 ≡ a [ZMOD p] := ⟨x, s12_2⟩
    exact hH7 s12_3
  -- 13. proof
  have s13 : ∀ x : ℤ, x ∈ Finset.Icc 1 (p - 1) → f (f x) = x := by
    intro x hK7
    have hK7_bounds := Finset.mem_Icc.mp hK7
    -- 13.1. instantiate x := x in line 11, from K7
    have s13_1 : f x ∈ Finset.Icc (1 : ℤ) (p - 1) := by exact (s11 x hK7)
    -- 13.2. instantiate x := f(x) in line 8, from 13.1
    have s13_2 : f (f x) ∈ Finset.Icc (0 : ℤ) (p - 1) := by exact (s8 (f x) s13_1)
    -- 13.3. membership, from 13.2
    have r644_1 : f x ∈ Finset.Icc (1 : ℤ) (p - 1) := by exact s13_1
    -- 13.4. calculation
    have r648_1 : f x ∈ Finset.Icc (1 : ℤ) (p - 1) := by exact s13_1
    have s13_4 : f (f x) * f x ≡ x * f x [ZMOD p] := by
      calc f (f x) * f x = f x * f (f x) := by ring1
        _ ≡ a [ZMOD p] := by exact (s10 (f x) r648_1)
        _ ≡ x * f x [ZMOD p] := (s10 x hK7).symm
    -- 13.5. lem:coprime-below-prime, from H2, 13.1
    have r656_1 : f x < p := by linarith only [(Finset.mem_Icc.mp s13_1).2]
    have s13_5 : (Int.gcd (f x) p : ℤ) = 1 := by exact (Parley.Proofs.Wiedijk.Wilson.CoprimeBelowPrime.coprime_below_prime (p := p) hH1 hH2 (a := f x) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp s13_1).1) r656_1)
    -- 13.6. thm:congruent-cancel c := f(x), from 13.1, 13.3, 13.4, 13.5
    have s13_6 : f (f x) ≡ x [ZMOD p] := by exact (Parley.Items.Stdlib.Divisibility.thm_congruent_cancel (x := f (f x)) (y := x) (c := f x) (n := p) hH1 s13_4 s13_5)
    -- 13.7. mun:in-subset, from K7, 6
    have s13_7 : x ∈ Finset.Icc (0 : ℤ) (p - 1) := by
      have hI : x ∈ Finset.Icc (0 : ℤ) (p - 1) := by (have hyp := ((Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc (1 : ℤ) (p - 1) : Set ℤ)) (Y := (Set.Icc (0 : ℤ) (p - 1) : Set ℤ)) (u := x) s6 (by simpa only [Finset.mem_Icc, Set.mem_Icc] using hK7))); simp only [Finset.mem_Icc]; exact hyp)
      exact hI
    -- 13.8. mun:congruent-in-range, from 13.2, 13.6, 13.7
    have r666_1 : f x ∈ Finset.Icc (1 : ℤ) (p - 1) := by exact s13_1
    exact (Parley.Items.Stdlib.Divisibility.mun_congruent_in_range (n := p) hH1 (x := f (f x)) s13_2 (y := x) s13_7 s13_6)
  -- 14. mun:function-into, from 11
  have s14 : Set.MapsTo f (Set.Icc (1 : ℤ) (p - 1) : Set ℤ) (Set.Icc (1 : ℤ) (p - 1) : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := f) (X := (Set.Icc (1 : ℤ) (p - 1) : Set ℤ)) (Y := (Set.Icc (1 : ℤ) (p - 1) : Set ℤ)) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s11))
  -- 15. mun:range-finite
  have s15 : (Set.Icc (1 : ℤ) (p - 1) : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := p - 1))
  -- 16. mun:range-in-integers
  have s16 : (Set.Icc (1 : ℤ) (p - 1) : Set ℤ) ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_in_integers (a := (1 : ℤ)) (b := p - 1))
  -- 17. obtain m: thm:paired-product-to, from 10, 12, 13, 14, 15, 16
  obtain ⟨m, s17a, ⟨s17b, s17c_obtained⟩⟩ := (Parley.Proofs.Wiedijk.QuadraticReciprocity.PairedProductTo.paired_product_to (X := (Set.Icc (1 : ℤ) (p - 1) : Set ℤ)) s16 s15 (n := p) hH1 (a := a) (f := f) s14 (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s13) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s12) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s10))
  have s17c : (∏ x ∈ Finset.Icc (1 : ℤ) (p - 1), (x : ℤ)) ≡ a ^ m.toNat [ZMOD p] := by (have hyp := s17c_obtained; simp only [LeanBridges.Sums.finprod_Icc] at hyp; exact hyp)
  -- 18. mun:range-size n := p − 1, from 5
  have s18 : ((Set.Icc (1 : ℤ) (p - 1) : Set ℤ).ncard : ℤ) = p - 1 := by exact (Parley.Items.Stdlib.Counting.mun_range_size (n := p - 1) s5)
  -- 19. calculation
  have s19 : 2 * m = 2 * h := by
    calc 2 * m = ((Set.Icc (1 : ℤ) (p - 1) : Set ℤ).ncard : ℤ) := s17b.symm
      _ = p - 1 := s18
      _ = 2 * h := by linear_combination hH4
  -- 20. algebra, from 19
  have s20 : m = h := by qify at *; linear_combination ((1 / 2 : ℚ)) * s19
  -- 21. substitute m = h (line 20) into line 17
  have s21 : (∏ k ∈ Finset.Icc (1 : ℤ) (p - 1), (k : ℤ)) ≡ a ^ h.toNat [ZMOD p] := by (have hyp := Eq.subst (motive := (fun t : ℤ => (∏ x ∈ Finset.Icc (1 : ℤ) (p - 1), (x : ℤ)) ≡ a ^ t.toNat [ZMOD p])) s20 s17c; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 22. mun:factorial-product n := p − 1, from 5
  have s22 : (LeanBridges.Counting.factorial (p - 1) : ℤ) = (∏ k ∈ Finset.Icc (1 : ℤ) (p - 1), (k : ℤ)) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_product (n := p - 1) s5)
  -- 23. substitute (p − 1)! = ∏(k = 1 to p − 1) k (line 22) into line 21
  have r701_1 : 0 ≤ p - 1 := by exact s5
  have s23 : (LeanBridges.Counting.factorial (p - 1) : ℤ) ≡ a ^ h.toNat [ZMOD p] := Eq.subst (motive := (fun t : ℤ => t ≡ a ^ h.toNat [ZMOD p])) s22.symm s21
  -- 24. calculation
  have r705_1 : 0 ≤ p - 1 := by exact s5
  calc a ^ h.toNat ≡ (LeanBridges.Counting.factorial (p - 1) : ℤ) [ZMOD p] := s23.symm
    _ ≡ -1 [ZMOD p] := by exact (Parley.Proofs.Wiedijk.Wilson.Wilson.wilson (p := p) hH1 hH2)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.EulerCriterionNotSquare
