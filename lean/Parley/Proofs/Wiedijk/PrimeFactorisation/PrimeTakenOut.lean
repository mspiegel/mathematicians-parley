module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/prime-factorisation.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTakenOut

lemma prime_taken_out (K : ℤ) (hH1 : 0 < K) (m : ℤ) (hH2 : m ∈ Finset.Icc (1 : ℤ) (K + 1)) (hH3 : 1 < m) :
    (∃ p : ℤ, 0 < p ∧ ((Nat.Prime p.toNat ∧ p ∣ m) ∧ (∃ r : ℤ, r ∈ Finset.Icc 1 K ∧ (r ∣ m ∧ m = p * r)))) := by
  -- 1. obtain p: thm:prime-factor, from H3
  obtain ⟨p, s1a, ⟨s1b, s1c⟩⟩ := (Parley.Items.Stdlib.Divisibility.thm_prime_factor (m := m) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH2).1) hH3)
  have hD2_kind : ∃ m₀ : ℤ, 0 < m₀ ∧ (m₀ : ℚ) = (m : ℚ) / (p : ℚ) := by exact ((Parley.Items.Stdlib.Divisibility.mun_divides_quotient (n := m) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH2).1) (d := p) s1a)).mp s1c
  obtain ⟨r, hD2_pos, hD2⟩ := hD2_kind
  -- 2. algebra, from D2
  have s2 : m = p * r := by
    qify at ⊢
    simp only [hD2] at ⊢
    push_cast at ⊢
    have hz1 : (p : ℚ) ≠ 0 := (by positivity); field
  -- 3. def:prime, from 1
  have s3 : p > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := p) s1a)).mp s1b).1
  -- 4. inequalities, from 3
  have s4 : p - 1 > 0 := by linarith only [s3]
  -- 5. mun:product-positive x := p − 1, y := r, from D2, 4
  have s5 : (p - 1) * r > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := p - 1) (y := r) s4 hD2_pos)
  -- 6. substitute
  have s6 : m - r > 0 := by
    have c1 : (p - 1) * r = m - r := by linear_combination (-1) * s2
    have row1 : m - r > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) c1 s5
    exact row1
  -- 7. inequalities
  have s7 : r < m := by linarith only [s6]
  -- 8. mun:range-bounds a := 1, b := K + 1, k := m, from H2
  have s8 : m ≤ K + 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := K + 1) (k := m) hH2)
  -- 9. transitivity, from 7, 8
  have s9 : r < K + 1 := by exact lt_of_lt_of_le s7 s8
  -- 10. mun:integer-step m := r, n := K + 1, from 9
  have s10 : r + 1 ≤ K + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := r) (n := K + 1) s9)
  -- 11. inequalities
  have s11 : r ≤ K := by linarith only [s10]
  -- 12. def:range-between k := r, a := 1, b := K, from D2, 11
  have s12 : r ∈ Finset.Icc (1 : ℤ) K := ((Parley.Items.Stdlib.Sums.def_range_between (k := r) (a := (1 : ℤ)) (b := K))).mpr ⟨hD2_pos, s11⟩
  -- 13. mun:divides-multiple
  have r221_1 : r ∣ r := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := r))
  have s13 : r ∣ r * p := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := r) (a := r) (x := p) r221_1)
  -- 14. substitute
  have s14 : r ∣ m := by
    have c1 : r * p = m := by linear_combination (-1) * s2
    have row1 : r ∣ m := Eq.subst (motive := (fun t : ℤ => r ∣ t)) c1 s13
    exact row1
  -- 15. exhibit, from 2, 12, 14
  have s15 : ∃ r : ℤ, r ∈ Finset.Icc 1 K ∧ (r ∣ m ∧ m = p * r) := ⟨r, s12, ⟨s14, s2⟩⟩
  -- 16. exhibit, from 1, 15
  exact ⟨p, s1a, ⟨⟨s1b, s1c⟩, s15⟩⟩

end Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTakenOut
