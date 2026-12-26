module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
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
public import Parley.Proofs.Wiedijk.Euler.Euler

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimePowerOne

lemma prime_power_one (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (a : ℤ) (hH4 : ¬ p ∣ a) :
    (∃ m : ℤ, (m : ℚ) = (a : ℚ) ^ (p - 1) ∧ m ≡ (1 : ℤ) [ZMOD p]) := by
  -- 1. calculation
  have s1 : (Int.gcd a p : ℤ) = 1 := by
    calc (Int.gcd a p : ℤ) = (Int.gcd p a : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := a) (b := p))
      _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_prime_coprime (p := p) hH1 hH2 (a := a) hH4)
  -- 2. thm:euler n := p, from 1
  have r395_1 : 0 < (Nat.totient p.toNat : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_phi_natural (n := p) hH1)
  have s2 : a ^ Nat.totient p.toNat ≡ (1 : ℤ) [ZMOD p] := by exact (Parley.Proofs.Wiedijk.Euler.Euler.euler (n := p) hH1 (a := a) s1)
  -- 3. substitute
  have r399_1 : 0 ≤ p - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := p) hH1)
  have whole1 : ((a : ℚ) : ℚ) ^ (p - 1).toNat = (a : ℚ) ^ (p - 1) := by rw [← zpow_natCast, Int.toNat_of_nonneg r399_1]
  refine ⟨(a ^ (p - 1).toNat), by (push_cast; simp only [whole1]), ?_⟩
  exact (by
    have c1 : (Nat.totient p.toNat : ℤ) = p - 1 := by exact (Parley.Items.Stdlib.Divisibility.thm_phi_prime (p := p) hH1 hH2)
    have row1 : (a ^ (p - 1).toNat) ≡ (1 : ℤ) [ZMOD p] := by
      have e_nat : Nat.totient p.toNat = (p - 1).toNat := by (have hyp := c1; omega)
      (have hyp := Eq.subst (motive := (fun t : ℕ => a ^ t ≡ (1 : ℤ) [ZMOD p])) e_nat s2; push_cast at hyp ⊢; exact_mod_cast hyp)
    exact row1)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimePowerOne
