module

public import PowerTactics
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentPower
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimePowerOne

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.EulerCriterionSquare

theorem euler_criterion_square (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (h : ℤ) (hH3 : 0 < h) (hH4 : p = 2 * h + 1) (a : ℤ) (hH6 : ¬ p ∣ a) (hH7 : ∃ b : ℤ, b ^ 2 ≡ a [ZMOD p]) :
    a ^ h.toNat ≡ (1 : ℤ) [ZMOD p] := by
  -- 1. obtain b from H7
  obtain ⟨b, s1⟩ := hH7
  -- 2. contradiction
  have s2 : ¬ p ∣ b := by
    intro hS
    -- 2.1. thm:prime-divides-power, from H2, S
    have s2_1 : p ∣ b ^ 2 := ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_power (p := p) hH1 hH2 (a := b) (n := (2 : ℤ)) (by norm_num))).mpr hS
    -- 2.2. mun:congruent-divides, from 1, 2.1
    have s2_2 : p ∣ a := by exact ((Parley.Items.Stdlib.Divisibility.mun_congruent_divides (m := p) (a := b ^ 2) (b := a) s1)).mp s2_1
    exact hH6 s2_2
  -- 3. lem:prime-power-one, from H2, 2
  have r431_1 : 0 ≤ p - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := p) hH1)
  have s3 : ∃ m : ℤ, (m : ℚ) = (b : ℚ) ^ (p - 1) ∧ m ≡ (1 : ℤ) [ZMOD p] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimePowerOne.prime_power_one (p := p) hH1 hH2 (a := b) s2)
  -- 4. algebra, from H4
  have s4 : p - 1 = 2 * h := by linear_combination hH4
  -- 5. substitute p − 1 = 2·h (line 4) into line 3
  have s5 : b ^ (2 * h).toNat ≡ (1 : ℤ) [ZMOD p] := by exact parley_witness_at (Eq.subst (motive := (fun t : ℤ => ∃ m : ℤ, (m : ℚ) = (b : ℚ) ^ t ∧ m ≡ (1 : ℤ) [ZMOD p])) s4 s3) _ (by simp only [parley_zpow_toNat (n := 2 * h) (h := mul_nonneg (by norm_num) (le_of_lt hH3))]; norm_cast)
  -- 6. lem:congruent-power, from 1
  have s6 : (b ^ 2) ^ h.toNat ≡ a ^ h.toNat [ZMOD p] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentPower.congruent_power (a := b ^ 2) (b := a) (n := p) hH1 s1 (k := h) (le_of_lt hH3))
  -- 7. substitute
  have s7 : b ^ (2 * h).toNat ≡ a ^ h.toNat [ZMOD p] := by
    have c1 : (b ^ 2) ^ h.toNat = b ^ (2 * h).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_power (a := b) (m := (2 : ℤ)) (by norm_num) (n := h) (le_of_lt hH3)).symm
    have row1 : b ^ (2 * h).toNat ≡ a ^ h.toNat [ZMOD p] := Eq.subst (motive := (fun t : ℤ => t ≡ a ^ h.toNat [ZMOD p])) c1 s6
    exact row1
  -- 8. calculation
  calc a ^ h.toNat ≡ b ^ (2 * h).toNat [ZMOD p] := s7.symm
    _ ≡ 1 [ZMOD p] := s5

end Parley.Proofs.Wiedijk.QuadraticReciprocity.EulerCriterionSquare
