module

public import Counting
public import Batteries.Tactic.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sequences
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.ETranscendental.FactorsNotDivisible
public import Parley.Proofs.Wiedijk.ETranscendental.IntegersNearThePowersOfE
public import Parley.Proofs.Wiedijk.ETranscendental.RelationShrinks
public import Parley.Proofs.Wiedijk.InfinitelyManyPrimes.PrimeAbove
public import Parley.Stdlib.Sequences.LimitPowerOverFactorial

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.ConstantTermZero

lemma constant_term_zero (d : ℤ) (hH1 : 0 ≤ d) (a : ℤ → ℤ) (hH3 : (∑ k ∈ Finset.Icc (0 : ℤ) d, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) = 0) :
    a 0 = 0 := by
  -- the theorem. contradiction
  by_contra (hS : a 0 ≠ 0)
  have hD3_kind : 0 < d + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := d) hH1)
  set! ν : ℤ := d + 1 with hD3
  have hD3_pos := hD3_kind
  set! c : ℝ := (ν : ℝ) * Real.exp (ν : ℝ) * (ν : ℝ) ^ ν.toNat with hD4
  set! X : ℝ := (ν : ℝ) ^ (ν + 1).toNat with hD5
  set! W : ℝ := ∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ) with hD6
  -- 1. mun:abs-nonneg x := a(k), from H2
  have s1 : ∀ k : ℤ, k ∈ Finset.Icc 0 d → abs (a k) ≥ 0 := by
    intro k h_k
    have hI : abs (a k) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (a k : ℂ))))
    exact hI
  -- 2. mun:sum-nonneg a := 0, b := d, from 1
  have s2 : (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k) : ℤ)) ≥ 0 := by exact (Parley.Items.Stdlib.Sums.mun_sum_nonneg (t := (fun k : ℤ => abs (a k))) (a := (0 : ℤ)) (b := d) s1)
  -- 3. restate D6, 2
  have s3 : W ≥ 0 := by (have hyp := s2; simp only [hD6] at hyp ⊢; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 4. mun:exp-positive x := ν
  have s4 : Real.exp (ν : ℝ) > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := (ν : ℝ)))
  -- 5. inequalities
  have s5 : Real.exp (ν : ℝ) ≥ 0 := by linarith only [s4]
  -- 6. inequalities, from D3
  have s6 : ν ≥ 0 := by linarith only [hD3_pos, hD3]
  -- 7. mun:product-nonneg x := ν, y := exp(ν), from 5, 6
  have s7 : (ν : ℝ) * Real.exp (ν : ℝ) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := (ν : ℝ)) (y := Real.exp (ν : ℝ)) (by exact_mod_cast s6) s5)
  -- 8. mun:power-nonneg a := ν, m := ν, from 6
  have s8 : ν ^ ν.toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := ν) (m := ν) (le_of_lt hD3_pos) s6)
  -- 9. mun:product-nonneg x := ν·exp(ν), y := ν^ν, from 7, 8
  have s9 : (ν : ℝ) * Real.exp (ν : ℝ) * (ν : ℝ) ^ ν.toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := (ν : ℝ) * Real.exp (ν : ℝ)) (y := (ν : ℝ) ^ ν.toNat) s7 (by exact_mod_cast s8))
  -- 10. restate D4, 9
  have s10 : c ≥ 0 := by exact s9
  -- 11. mun:product-nonneg x := W, y := c, from 3, 10
  have s11 : W * c ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := W) (y := c) s3 s10)
  set! w : ℝ := W * c + 1 with hD7
  -- 12. inequalities, from D7, 11
  have s12 : w > 0 := by linarith only [s11, hD7]
  -- 13. mun:reciprocal-positive x := w, from 12
  have s13 : 1 / w > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := w) s12)
  -- 14. inequalities
  have s14 : w ≠ 0 := ne_of_gt (by linarith only [s12])
  set! ε : ℝ := 1 / w with hD8
  -- 15. restate D8, 13
  have s15 : ε > 0 := by exact s13
  -- 16. thm:limit-power-over-factorial x := X
  have s16 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (X ^ a.toNat / (LeanBridges.Counting.factorial a : ℝ) - 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitPowerOverFactorial.limit_power_over_factorial (x := X))
  -- 17. def:sequence-limit x := (n ∈ ℕ ↦ X^n/n!), L := 0, from 16
  have s17 : ∀ δ : ℝ, δ > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (X ^ n.toNat / (LeanBridges.Counting.factorial n : ℝ) - 0) < δ)) := s16
  -- 18. instantiate δ := ε in line 17, from 15
  have s18 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (X ^ n.toNat / (LeanBridges.Counting.factorial n : ℝ) - 0) < ε) := by exact (s17 ε s15)
  -- 19. obtain N from line 18
  obtain ⟨N, s19a, s19b⟩ := s18
  have hD9_kind : 0 ≤ abs (a 0) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_integer (z := a 0))
  set! α : ℤ := abs (a 0) with hD9
  have hD9_pos := hD9_kind
  -- 20. mun:nat-plus-nat0 a := N + ν, b := α
  have s20 : 0 < N + ν + α := by exact (Parley.Items.Stdlib.Numbers.mun_nat_plus_nat0 (a := N + ν) (add_pos (s19a) (hD3_pos)) (b := α) hD9_pos)
  -- 21. obtain p: thm:prime-above n := N + ν + α, from 20
  obtain ⟨p, s21a, ⟨s21b, s21c⟩⟩ := (Parley.Proofs.Wiedijk.InfinitelyManyPrimes.PrimeAbove.prime_above (n := N + ν + α) s20)
  -- 22. mun:integer-step m := N + ν + α, n := p, from 21
  have s22 : N + ν + α + 1 ≤ p := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := N + ν + α) (n := p) s21c)
  set! j : ℤ := p - 1 with hD10
  -- 23. inequalities, from D10, 22
  have s23 : j ≥ N + ν + α := by linarith only [s22, hD10]
  -- 24. inequalities, from D3, D9
  have s24 : N ≤ N + ν + α := by linarith only [hD3_pos, hD9_pos, hD3, hD9]
  -- 25. transitivity, from 23, 24
  have s25 : j ≥ N := by exact le_trans s24 s23
  -- 26. transitivity, from 19, 25
  have s26 : 0 < j := by exact lt_of_lt_of_le s19a s25
  -- 27. mun:pos-int-nat m := j, from 26
  have s27 : 0 < j := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := j) s26)
  -- 28. algebra, from D10
  have s28 : j + 1 = p := by
    simp only [hD10] at ⊢
    ring1
  -- 29. lem:integers-near-the-powers-of-e n := ν, from 27
  have s29 : ∃ A : ℤ, j + 1 ∣ A - (∏ i ∈ Finset.Icc (1 : ℤ) ν, ((0 - i) ^ (j + 1).toNat : ℤ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 ν → (∃ N : ℤ, abs (((j : ℝ) + 1) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ (ν : ℝ) * Real.exp (ν : ℝ) * (ν : ℝ) ^ ν.toNat * (((ν : ℝ) ^ (ν + 1).toNat) ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ)))) := by exact (Parley.Proofs.Wiedijk.ETranscendental.IntegersNearThePowersOfE.integers_near_the_powers_of_e (n := ν) hD3_pos (j := j) s27)
  -- 30. substitute j + 1 = p (line 28) into line 29
  have r2518_1 : (LeanBridges.Counting.factorial j : ℤ) ≠ 0 := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nonzero (n := j) (le_of_lt s27))
  have s30 : ∃ A : ℤ, p ∣ A - (∏ i ∈ Finset.Icc (1 : ℤ) ν, ((0 - i) ^ p.toNat : ℤ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 ν → (∃ N : ℤ, abs ((p : ℝ) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ (ν : ℝ) * Real.exp (ν : ℝ) * (ν : ℝ) ^ ν.toNat * (((ν : ℝ) ^ (ν + 1).toNat) ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ)))) := by
    have e_line : ∃ A : ℤ, j + 1 ∣ A - (∏ i ∈ Finset.Icc (1 : ℤ) ν, ((0 - i) ^ (j + 1).toNat : ℤ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 ν → (∃ N : ℤ, abs (((j + 1 : ℤ) : ℝ) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ (ν : ℝ) * Real.exp (ν : ℝ) * (ν : ℝ) ^ ν.toNat * (((ν : ℝ) ^ (ν + 1).toNat) ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ)))) := by exact_mod_cast s29
    exact Eq.subst (motive := (fun t : ℤ => ∃ A : ℤ, t ∣ A - (∏ i ∈ Finset.Icc (1 : ℤ) ν, ((0 - i) ^ t.toNat : ℤ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 ν → (∃ N : ℤ, abs ((t : ℝ) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ (ν : ℝ) * Real.exp (ν : ℝ) * (ν : ℝ) ^ ν.toNat * (((ν : ℝ) ^ (ν + 1).toNat) ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ)))))) s28 e_line
  -- 31. obtain A from line 30
  obtain ⟨A, ⟨s31a, s31b⟩⟩ := s30
  set! r : ℝ := X ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ) with hD11
  set! E : ℝ := c * r with hD12
  -- 32. restate D4, D5, D11, D12, 31
  have s32 : ∀ k : ℤ, k ∈ Finset.Icc 1 ν → (∃ N : ℤ, abs ((p : ℝ) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ E) := by exact s31b
  -- 33. proof
  have s33 : ∀ k : ℤ, k ∈ Finset.Icc 1 d → (∃ N : ℤ, abs ((p : ℝ) * (N : ℝ) - Real.exp (k : ℝ) * (A : ℝ)) ≤ E) := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 33.1. mun:range-extended, from K1
    have s33_1 : k ∈ Finset.Icc (1 : ℤ) (d + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_extended (a := (1 : ℤ)) (b := d) (k := k) hK1)
    -- 33.2. substitute d + 1 = ν (D3) into line 33.1
    have s33_2 : k ∈ Finset.Icc (1 : ℤ) ν := Eq.subst (motive := (fun t : ℤ => k ∈ Finset.Icc (1 : ℤ) t)) hD3.symm s33_1
    -- 33.3. instantiate k := k in line 32, from 33.2
    exact (s32 k s33_2)
  -- 34. mun:power-nonneg a := ν, m := ν + 1, from D5, 6
  have s34 : X ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := (ν : ℝ)) (m := ν + 1) (add_nonneg (le_of_lt hD3_pos) (by norm_num)) (by exact_mod_cast s6))
  -- 35. mun:power-nonneg a := X, m := j, from 27, 34
  have s35 : X ^ j.toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := X) (m := j) (le_of_lt s27) s34)
  -- 36. mun:factorial-nat n := j, from 27
  have s36 : 0 < (LeanBridges.Counting.factorial j : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := j) (le_of_lt s27))
  -- 37. inequalities, from 36
  have s37 : (LeanBridges.Counting.factorial j : ℤ) > 0 := by linarith only [s36]
  -- 38. mun:quotient-nonneg x := X^j, y := j!, from D11, 27, 35, 37
  have s38 : r ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := X ^ j.toNat) (y := (LeanBridges.Counting.factorial j : ℝ)) s35 (by exact_mod_cast s37))
  -- 39. mun:product-nonneg x := c, y := r, from D12, 10, 38
  have s39 : E ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := c) (y := r) s10 s38)
  -- 40. lem:relation-shrinks, from 33, 39
  have s40 : ∀ m : ℤ, 0 ≤ m → m ≤ d → (∃ Z : ℤ, abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - (∑ k ∈ Finset.Icc (0 : ℤ) m, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) m, (abs (a k : ℝ) : ℝ)) * E) := by exact (Parley.Proofs.Wiedijk.ETranscendental.RelationShrinks.relation_shrinks (n := d) hH1 (a := a) (p := p) s21a (A := A) (E := E) s39 s33)
  -- 41. instantiate m := d in line 40
  have s41 : d ≤ d → (∃ Z : ℤ, abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - (∑ k ∈ Finset.Icc (0 : ℤ) d, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) * E) := by exact (s40 d hH1)
  -- 42. inequalities
  have s42 : d ≤ d := by linarith
  -- 43. mun:modus-ponens P := d ≤ d, from 41, 42
  have s43 : ∃ Z : ℤ, abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - (∑ k ∈ Finset.Icc (0 : ℤ) d, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) * E := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := d ≤ d) (Q := ∃ Z : ℤ, abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - (∑ k ∈ Finset.Icc (0 : ℤ) d, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) * E) s41 s42)
  -- 44. obtain Z from line 43
  obtain ⟨Z, s44⟩ := s43
  set! z : ℤ := a 0 * A + p * Z with hD13
  -- 45. substitute
  have s45 : abs (z : ℝ) ≤ W * E := by
    have c1 : (∑ k ∈ Finset.Icc (0 : ℤ) d, ((a k : ℝ) * Real.exp (k : ℝ) : ℝ)) = 0 := congrArg (fun t : ℝ => t) hH3
    have row1 : abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - 0 * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) * E := Eq.subst (motive := (fun t : ℝ => abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - t * (A : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) * E)) c1 s44
    have c2 : a 0 * A + p * Z - 0 * A = a 0 * A + p * Z := by ring1
    have row2 : abs ((a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ)) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) * E := by
      have e_w : (a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) - 0 * (A : ℝ) = (a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) c2; push_cast at hyp ⊢; linear_combination hyp
      exact Eq.subst (motive := (fun t : ℝ => abs t ≤ (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) * E)) e_w row1
    have c3 : a 0 * A + p * Z = z := congrArg (fun t : ℤ => t) hD13.symm
    have row3 : abs (z : ℝ) ≤ (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) * E := by
      have e_w : (a 0 : ℝ) * (A : ℝ) + (p : ℝ) * (Z : ℝ) = (z : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) c3; push_cast at hyp ⊢; linear_combination hyp
      exact Eq.subst (motive := (fun t : ℝ => abs t ≤ (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) * E)) e_w row2
    have c4 : (∑ k ∈ Finset.Icc (0 : ℤ) d, (abs (a k : ℝ) : ℝ)) = W := congrArg (fun t : ℝ => t) hD6.symm
    have row4 : abs (z : ℝ) ≤ W * E := Eq.subst (motive := (fun t : ℝ => abs (z : ℝ) ≤ t * E)) c4 row3
    exact row4
  -- 46. instantiate n := j in line 19, from 25, 27
  have s46 : abs (X ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ) - 0) < ε := by exact (s19b j s27 s25)
  -- 47. substitute
  have r2598_1 : 0 ≤ j := by exact le_of_lt s27
  have s47 : abs r < ε := by
    have c1 : X ^ j.toNat / (LeanBridges.Counting.factorial j : ℝ) - 0 = r := by (have hyp := congrArg (fun t : ℝ => t - 0) hD11.symm; push_cast [sub_zero] at hyp ⊢; exact_mod_cast hyp)
    have row1 : abs r < ε := Eq.subst (motive := (fun t : ℝ => abs t < ε)) c1 s46
    exact row1
  -- 48. def:abs x := r, from 38
  have s48 : abs r = r := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := r)) s38
  -- 49. substitute |r| = r (line 48) into line 47
  have s49 : r < ε := Eq.subst (motive := (fun t : ℝ => t < ε)) s48 s47
  -- 50. calculation
  have r2610_1 : w ≠ 0 := by exact s14
  have s50 : w * r < 1 := by
    calc w * r < w * ε := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := r) (y := ε) (c := w) s12)).mp s49
      _ = 1 := by
          simp only [hD8] at s49 ⊢
          have hz1 : w ≠ 0 := r2610_1; field
  -- 51. algebra, from D7, D12
  have s51 : W * E = w * r - r := by
    simp only [hD7, hD12] at ⊢
    ring1
  -- 52. inequalities
  have s52 : w * r - r ≤ w * r := by linarith only [s38]
  -- 53. calculation
  have s53 : abs z < 1 := by
    rify
    calc abs (z : ℝ) ≤ W * E := s45
      _ = w * r - r := s51
      _ ≤ w * r := s52
      _ < 1 := s50
  -- 54. contradiction
  have s54 : z = 0 := by
    by_contra (hS1 : z ≠ 0)
    -- 54.1. mun:nonzero-integer-abs, from S1
    have s54_1 : abs z ≥ 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nonzero_integer_abs (z := z) hS1)
    -- 54.2. inequalities, from 53
    have s54_2 : ¬ abs z ≥ 1 := by linarith only [s53]
    exact s54_2 s54_1
  -- 55. algebra, from D13, 54
  have s55 : a 0 * A = p * -Z := by
    simp only [hD13] at s54
    linear_combination s54
  -- 56. def:divides d := p, n := a(0)·A, from 55
  have s56 : p ∣ a 0 * A := ((Parley.Items.Stdlib.Divisibility.def_divides (d := p) (n := a 0 * A))).mpr ⟨-Z, s55⟩
  -- 57. thm:prime-divides-product m := a(0), n := A, from H2, 21, 56
  have s57 : p ∣ a 0 ∨ p ∣ A := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_product (p := p) s21a s21b (m := a 0) (n := A))).mp s56
  -- 58. contradiction
  have s58 : ¬ p ∣ a 0 := by
    intro hS2
    -- 58.1. obtain q: def:divides d := p, n := a(0), from H2, S2
    obtain ⟨q, s58_1⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := p) (n := a 0))).mp hS2
    -- 58.2. inequalities, from 21
    have s58_2 : p ≥ 0 := by linarith only [s21a]
    -- 58.3. def:abs x := p, from 58.2
    have s58_3 : abs p = p := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := p)) s58_2
    -- 58.4. calculation
    have s58_4 : abs (a 0) = p * abs q := by
      calc abs (a 0) = abs (p * q) := congrArg (fun t : ℤ => abs t) s58_1
        _ = abs p * abs q := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := p) (y := q))
        _ = p * abs q := congrArg (fun t : ℤ => t * abs q) s58_3
    -- 58.5. restate D9, 58.4
    have s58_5 : α = p * abs q := by exact s58_4
    -- 58.6. mun:nonzero-integer-abs z := a(0), from H2, S
    have s58_6 : abs (a 0) ≥ 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nonzero_integer_abs (z := a 0) hS)
    -- 58.7. restate D9, 58.6
    have s58_7 : α ≥ 1 := by exact s58_6
    -- 58.8. inequalities, from 58.7
    have s58_8 : 0 < α := by linarith only [s58_7]
    -- 58.9. mun:pos-int-nat m := α, from 58.8
    have s58_9 : 0 < α := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := α) s58_8)
    -- 58.10. def:divides d := p, n := α, from 58.5
    have s58_10 : p ∣ α := ((Parley.Items.Stdlib.Divisibility.def_divides (d := p) (n := α))).mpr ⟨abs q, s58_5⟩
    -- 58.11. inequalities, from D3, 19
    have s58_11 : α < N + ν + α := by linarith only [hD3_pos, s19a, hD3]
    -- 58.12. transitivity, from 58.11, 21
    have s58_12 : α < p := by exact lt_trans s58_11 s21c
    -- 58.13. mun:below-not-divisible n := p, x := α, from 58.9, 58.12
    have s58_13 : ¬ p ∣ α := by exact (Parley.Items.Stdlib.Divisibility.mun_below_not_divisible (n := p) s21a (x := α) s58_9 s58_12)
    exact s58_13 s58_10
  -- 59. mun:disjunctive-syllogism-left P := p divides a(0), from 57, 58
  have s59 : p ∣ A := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := p ∣ a 0) (Q := p ∣ A) s57 s58)
  -- 60. lem:factors-not-divisible, from 21
  have s60 : ∀ m : ℤ, 0 ≤ m → m < p → True ∧ ¬ p ∣ (∏ i ∈ Finset.Icc (1 : ℤ) m, ((0 - i) ^ p.toNat : ℤ)) := by exact (Parley.Proofs.Wiedijk.ETranscendental.FactorsNotDivisible.factors_not_divisible (p := p) s21a s21b)
  -- 61. instantiate m := ν in line 60
  have s61 : ν < p → True ∧ ¬ p ∣ (∏ i ∈ Finset.Icc (1 : ℤ) ν, ((0 - i) ^ p.toNat : ℤ)) := by exact (s60 ν (le_of_lt hD3_pos))
  -- 62. inequalities, from D9, 19
  have s62 : ν < N + ν + α := by linarith only [hD9_pos, s19a, hD9]
  -- 63. transitivity, from 62, 21
  have s63 : ν < p := by exact lt_trans s62 s21c
  -- 64. mun:modus-ponens P := ν < p, from 61, 63
  have s64 : True ∧ ¬ p ∣ (∏ i ∈ Finset.Icc (1 : ℤ) ν, ((0 - i) ^ p.toNat : ℤ)) := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := ν < p) (Q := True ∧ ¬ p ∣ (∏ i ∈ Finset.Icc (1 : ℤ) ν, ((0 - i) ^ p.toNat : ℤ))) s61 s63)
  set! H : ℤ := ∏ i ∈ Finset.Icc (1 : ℤ) ν, ((0 - i) ^ p.toNat : ℤ) with hD14
  -- 65. restate D14, 31
  have s65 : p ∣ A - H := by exact s31a
  -- 66. mun:divides-difference d := p, a := A, b := A − H, from 59, 65
  have s66 : p ∣ A - (A - H) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := A) (b := A - H) s59 s65)
  -- 67. algebra
  have s67 : A - (A - H) = H := by ring1
  -- 68. restate D14, 64
  have s68 : ¬ p ∣ H := by exact s64.2
  -- 69. substitute A − (A − H) = H (line 67) into line 66
  have s69 : p ∣ H := Eq.subst (motive := (fun t : ℤ => p ∣ t)) s67 s66
  exact s68 s69

end Parley.Proofs.Wiedijk.ETranscendental.ConstantTermZero
