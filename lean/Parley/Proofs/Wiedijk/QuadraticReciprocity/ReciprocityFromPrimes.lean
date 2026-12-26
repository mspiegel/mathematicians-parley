module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTakenOut
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.OddDivisor
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityOfProduct

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityFromPrimes

lemma reciprocity_from_primes (N : ℤ) (hH1 : 0 < N) (k : ℤ) (hH2 : 0 ≤ k) (M : ℤ) (hH3 : 0 < M) (hH4 : True ∧ ¬ (2 : ℤ) ∣ M) (hH5 : ∀ p : ℤ, 0 < p → (∀ s : ℤ, 0 ≤ s → (Nat.Prime p.toNat ∧ p ∣ M) ∧ p = 2 * s + 1 → jacobiSym p N.toNat * jacobiSym N p.toNat = (-1) ^ (s * k).toNat)) (h : ℤ) (hH6 : 0 ≤ h) (hH7 : M = 2 * h + 1) :
    jacobiSym M N.toNat * jacobiSym N M.toNat = (-1) ^ (h * k).toNat := by
  -- 1. mun:symbol-of-one
  have s1 : jacobiSym (1 : ℤ) N.toNat = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_symbol_of_one (n := N) hH1)
  -- 2. mun:symbol-over-one
  have s2 : jacobiSym N (1 : ℤ).toNat = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_symbol_over_one (a := N))
  -- 3. algebra
  have s3 : 0 = 0 * k := by ring1
  -- 4. calculation
  have s4 : jacobiSym (1 : ℤ) N.toNat * jacobiSym N (1 : ℤ).toNat = (-1) ^ (0 * k).toNat := by
    calc jacobiSym (1 : ℤ) N.toNat * jacobiSym N (1 : ℤ).toNat = 1 * jacobiSym N (1 : ℤ).toNat := congrArg (fun t : ℤ => t * jacobiSym N (1 : ℤ).toNat) s1
      _ = 1 * 1 := congrArg (fun t : ℤ => 1 * t) s2
      _ = (-1) ^ 0 := by norm_num
      _ = (-1) ^ (0 * k).toNat := by
          have e_nat : 0 = (0 * k).toNat := by (have hyp := s3; omega)
          (have hyp := congrArg (fun t : ℕ => (((-1) ^ t) : ℤ)) e_nat; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 5. induction on K starting at 1
  have s5 : ∀ K : ℤ, 0 < K → (∀ m : ℤ, m ∈ Finset.Icc 1 K → (∀ j : ℤ, 0 ≤ j → m = 2 * j + 1 → m ∣ M → jacobiSym m N.toNat * jacobiSym N m.toNat = (-1) ^ (j * k).toNat)) := by
    intro K h_K
    replace h_K : 1 ≤ K := by omega
    induction K, h_K using LeanBridges.Functions.le_induction with
    | base =>
      intro m hK1
      have hK1_bounds := Finset.mem_Icc.mp hK1
      intro j hK2
      intro hA1
      intro hA2
      -- 5.1. inequalities, from K1
      have s5_1 : m = 1 := by linarith only [(Finset.mem_Icc.mp hK1).1, (Finset.mem_Icc.mp hK1).2]
      -- 5.2. algebra, from A1, 5.1
      have s5_2 : j = 0 := by qify at *; linear_combination (-(1 / 2 : ℚ)) * hA1 + ((1 / 2 : ℚ)) * s5_1
      -- 5.3. calculation
      calc jacobiSym m N.toNat * jacobiSym N m.toNat = jacobiSym (1 : ℤ) N.toNat * jacobiSym N (1 : ℤ).toNat := by (have hyp := congrArg (fun t : ℤ => jacobiSym t N.toNat * jacobiSym N t.toNat) s5_1; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = (-1) ^ (0 * k).toNat := s4
        _ = (-1) ^ (j * k).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ (t * k).toNat) : ℤ)) s5_2.symm; push_cast at hyp ⊢; exact_mod_cast hyp)
    | succ K hK3 hIH =>
      intro m hK4
      have hK4_bounds := Finset.mem_Icc.mp hK4
      intro j hK5
      intro hA3
      intro hA4
      -- 5.4. mun:le-cases, from K4
      have s5_4 : 1 < m ∨ 1 = m := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := (1 : ℤ)) (y := m))).mp (Finset.mem_Icc.mp hK4).1
      -- 5.5. cases, from 5.4
      rcases s5_4 with hC1 | hC2
      · skip
        -- 5.5.1. obtain p: lem:prime-taken-out, from C1, K4
        obtain ⟨p, s5_5_1a, ⟨⟨s5_5_1b, s5_5_1c⟩, s5_5_1d⟩⟩ := (Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTakenOut.prime_taken_out (K := K) (lt_of_lt_of_le zero_lt_one hK3) (m := m) hK4 hC1)
        -- 5.5.2. obtain r from line 5.5.1
        obtain ⟨r, s5_5_2a, ⟨s5_5_2b, s5_5_2c⟩⟩ := s5_5_1d
        -- 5.5.3. mun:divides-transitive, from A4, 5.5.1
        have s5_5_3 : p ∣ M := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := p) (e := m) (n := M) s5_5_1c hA4)
        -- 5.5.4. mun:divides-transitive, from A4, 5.5.2
        have s5_5_4 : r ∣ M := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := r) (e := m) (n := M) s5_5_2b hA4)
        -- 5.5.5. lem:odd-divisor, from H4, 5.5.3
        have s5_5_5 : True ∧ ¬ (2 : ℤ) ∣ p := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddDivisor.odd_divisor (N := M) hH3 hH4 (d := p) s5_5_1a s5_5_3)
        -- 5.5.6. lem:odd-divisor, from H4, 5.5.4
        have s5_5_6 : True ∧ ¬ (2 : ℤ) ∣ r := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddDivisor.odd_divisor (N := M) hH3 hH4 (d := r) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp s5_5_2a).1) s5_5_4)
        -- 5.5.7. obtain s: lem:odd-natural-form, from 5.5.5
        obtain ⟨s, s5_5_7a, s5_5_7b⟩ := (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm.odd_natural_form (n := p) s5_5_1a s5_5_5)
        -- 5.5.8. obtain t: lem:odd-natural-form, from 5.5.6
        obtain ⟨t, s5_5_8a, s5_5_8b⟩ := (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm.odd_natural_form (n := r) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp s5_5_2a).1) s5_5_6)
        -- 5.5.9. instantiate p := p, s := s in H5, from 5.5.1, 5.5.3, 5.5.7
        have s5_5_9 : jacobiSym p N.toNat * jacobiSym N p.toNat = (-1) ^ (s * k).toNat := by exact (hH5 p s5_5_1a s s5_5_7a ⟨⟨s5_5_1b, s5_5_3⟩, s5_5_7b⟩)
        -- 5.5.10. instantiate m := r, j := t in IH, from 5.5.2, 5.5.4, 5.5.8
        have s5_5_10 : jacobiSym r N.toNat * jacobiSym N r.toNat = (-1) ^ (t * k).toNat := by exact (hIH r s5_5_2a t s5_5_8a s5_5_8b s5_5_4)
        -- 5.5.11. lem:reciprocity-of-product, from 5.5.9, 5.5.10
        have s5_5_11 : jacobiSym (p * r) N.toNat * jacobiSym N (p * r).toNat = (-1) ^ ((2 * s * t + s + t) * k).toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityOfProduct.reciprocity_of_product (A := p) s5_5_1a (B := r) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp s5_5_2a).1) (N := N) hH1 (a := s) s5_5_7a (b := t) s5_5_8a (k := k) hH2 s5_5_9 s5_5_10)
        -- 5.5.12. calculation
        have s5_5_12 : 2 * j + 1 = (2 * s + 1) * (2 * t + 1) := by
          calc 2 * j + 1 = m := hA3.symm
            _ = p * r := s5_5_2c
            _ = (2 * s + 1) * r := congrArg (fun u : ℤ => u * r) s5_5_7b
            _ = (2 * s + 1) * (2 * t + 1) := congrArg (fun u : ℤ => (2 * s + 1) * u) s5_5_8b
        -- 5.5.13. algebra, from 5.5.12
        have s5_5_13 : j = 2 * s * t + s + t := by qify at *; linear_combination ((1 / 2 : ℚ)) * s5_5_12
        -- 5.5.14. calculation
        calc jacobiSym m N.toNat * jacobiSym N m.toNat = jacobiSym (p * r) N.toNat * jacobiSym N (p * r).toNat := congrArg (fun u : ℤ => jacobiSym u N.toNat * jacobiSym N u.toNat) s5_5_2c
          _ = (-1) ^ ((2 * s * t + s + t) * k).toNat := s5_5_11
          _ = (-1) ^ (j * k).toNat := by (have hyp := congrArg (fun u : ℤ => (((-1) ^ (u * k).toNat) : ℤ)) s5_5_13.symm; push_cast at hyp ⊢; exact_mod_cast hyp)
      · skip
        -- 5.5.15. algebra, from A3, C2
        have s5_5_15 : j = 0 := by qify at *; linear_combination (-(1 / 2 : ℚ)) * hA3 + (-(1 / 2 : ℚ)) * hC2
        -- 5.5.16. calculation
        calc jacobiSym m N.toNat * jacobiSym N m.toNat = jacobiSym (1 : ℤ) N.toNat * jacobiSym N (1 : ℤ).toNat := by (have hyp := congrArg (fun t : ℤ => jacobiSym t N.toNat * jacobiSym N t.toNat) hC2.symm; push_cast at hyp ⊢; exact_mod_cast hyp)
          _ = (-1) ^ (0 * k).toNat := s4
          _ = (-1) ^ (j * k).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ (t * k).toNat) : ℤ)) s5_5_15.symm; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 6. instantiate K := M in line 5
  have s6 : ∀ m : ℤ, m ∈ Finset.Icc 1 M → (∀ j : ℤ, 0 ≤ j → m = 2 * j + 1 → m ∣ M → jacobiSym m N.toNat * jacobiSym N m.toNat = (-1) ^ (j * k).toNat) := by intro m h_m; exact (s5 M hH3 m h_m)
  -- 7. def:range-between k := M, a := 1, b := M
  have r3224_1 : 1 ≤ M := by linarith only [hH3]
  have r3224_2 : M ≤ M := by linarith
  have s7 : M ∈ Finset.Icc (1 : ℤ) M := ((Parley.Items.Stdlib.Sums.def_range_between (k := M) (a := (1 : ℤ)) (b := M))).mpr ⟨r3224_1, r3224_2⟩
  -- 8. instantiate m := M, j := h in line 6, from H7, 7
  have r3229_1 : M ∣ M := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := M))
  exact (s6 M s7 h hH6 hH7 r3229_1)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityFromPrimes
