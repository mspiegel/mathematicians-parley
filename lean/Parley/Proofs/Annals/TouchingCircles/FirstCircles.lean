module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Proofs.Annals.TouchingCircles
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.FirstCircles

theorem first_circles :
    (((((((8 : ℤ) ∣ (-3 - 5 : ℤ) ∧ (8 : ℤ) ∣ (5 - 5 : ℤ)) ∧ (4 : ℤ) ∣ (8 : ℤ)) ∧ (4 : ℤ) ∣ (8 : ℤ)) ∧ (2 * ((-3) ^ 2 + 5 ^ 2 + 8 ^ 2 + 8 ^ 2) : ℤ) = (-3 + 5 + 8 + 8) ^ 2) ∧ (-3 + 5 + 8 + 8 : ℤ) > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ (-3 : ℤ)) ∧ p ∣ (5 : ℤ)) ∧ p ∣ (8 : ℤ)) ∧ p ∣ (8 : ℤ)))) := by
  -- 1. arithmetic
  have s1 : (8 : ℤ) ∣ (-3 - 5 : ℤ) := by norm_num
  -- 2. arithmetic
  have s2 : (8 : ℤ) ∣ (5 - 5 : ℤ) := by norm_num
  -- 3. arithmetic
  have s3 : (4 : ℤ) ∣ (8 : ℤ) := by norm_num
  -- 4. contradiction
  have s4 : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ (-3 : ℤ)) ∧ p ∣ (5 : ℤ)) ∧ p ∣ (8 : ℤ)) ∧ p ∣ (8 : ℤ))) := by
    intro hS
    -- 4.1. obtain p from S
    obtain ⟨p, s4_1a, ⟨⟨⟨⟨s4_1b, s4_1c⟩, s4_1d⟩, s4_1e⟩, s4_1f⟩⟩ := hS
    -- 4.2. mun:divides-combination, from 4.1
    have s4_2 : p ∣ (-3 * 3 + 5 * 2 : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_combination (e := p) (a := (-3 : ℤ)) (b := (5 : ℤ)) (x := (3 : ℤ)) (y := (2 : ℤ)) s4_1c s4_1d)
    -- 4.3. substitute
    have s4_3 : p ∣ (1 : ℤ) := by
      have c1 : (-3 * 3 + 5 * 2 : ℤ) = 1 := by norm_num
      have row1 : p ∣ (1 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s4_2; push_cast at hyp ⊢; exact_mod_cast hyp)
      exact row1
    -- 4.4. mun:divides-one, from 4.3
    have s4_4 : p = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_one (d := p) s4_1a s4_3)
    -- 4.5. def:prime, from 4.1
    have s4_5 : p > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := p) s4_1a)).mp s4_1b).1
    -- 4.6. substitute p = 1 (line 4.4) into line 4.5
    have s4_6 : (1 : ℤ) > 1 := by (have hyp := Eq.subst (motive := (fun t : ℤ => t > 1)) s4_4 s4_5; revert hyp; norm_num)
    exact absurd s4_6 (by norm_num)
  -- 5. D1, from 1, 2, 3, 4
  exact ⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s3⟩, by norm_num⟩, by norm_num⟩, s4⟩

end Parley.Proofs.Annals.TouchingCircles.FirstCircles
