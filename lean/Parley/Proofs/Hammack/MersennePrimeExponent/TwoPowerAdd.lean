module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/mersenne-prime-exponent.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.MersennePrimeExponent.TwoPowerAdd

lemma two_power_add (a : ℤ) (hH1 : 0 ≤ a) (b : ℤ) (hH2 : 0 ≤ b) :
    (2 ^ (a + b).toNat : ℤ) = 2 ^ a.toNat * 2 ^ b.toNat := by
  -- 1. induction on k starting at 0
  have s1 : ∀ k : ℤ, 0 ≤ k → (2 ^ (a + k).toNat : ℤ) = 2 ^ a.toNat * 2 ^ k.toNat := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. arithmetic
      have s1_1 : (2 ^ 0 : ℤ) = 1 := by norm_num
      -- 1.2. substitute 2⁰ = 1 (line 1.1)
      have s1_2 : (2 ^ a.toNat : ℤ) = 2 ^ a.toNat * 2 ^ 0 := by (have hyp := (congrArg (fun t : ℤ => 2 ^ a.toNat * t) s1_1).symm; push_cast [mul_one] at hyp ⊢; exact_mod_cast hyp)
      exact by (have hyp := s1_2; simp only [add_zero, Int.reduceToNat] at hyp ⊢; exact_mod_cast hyp)
    | succ k hK hIH =>
      -- 1.3. algebra
      have s1_3 : a + (k + 1) = a + k + 1 := by ring1
      -- 1.4. mun:exponent-step a := 2, m := k
      have s1_4 : (2 ^ (k + 1).toNat : ℤ) = 2 ^ k.toNat * 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := k) hK)
      -- 1.5. calculation
      calc (2 ^ (a + (k + 1)).toNat : ℤ) = 2 ^ (a + k + 1).toNat := by (have hyp := congrArg (fun t : ℤ => ((2 ^ t.toNat) : ℤ)) s1_3; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = 2 ^ (a + k).toNat * 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := a + k) (add_nonneg (hH1) (hK)))
        _ = 2 ^ a.toNat * 2 ^ k.toNat * 2 := congrArg (fun t : ℤ => t * 2) hIH
        _ = 2 ^ a.toNat * (2 ^ k.toNat * 2) := by ring1
        _ = 2 ^ a.toNat * 2 ^ (k + 1).toNat := congrArg (fun t : ℤ => 2 ^ a.toNat * t) s1_4.symm
  -- 2. instantiate k := b in line 1
  exact (s1 b hH2)

end Parley.Proofs.Hammack.MersennePrimeExponent.TwoPowerAdd
