module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Hammack.CongruentProducts.CongruentProducts

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentPower

lemma congruent_power (a : ℤ) (b : ℤ) (n : ℤ) (hH3 : 0 < n) (hH4 : a ≡ b [ZMOD n]) (k : ℤ) (hH5 : 0 ≤ k) :
    a ^ k.toNat ≡ b ^ k.toNat [ZMOD n] := by
  -- 1. induction on m starting at 0
  have s1 : ∀ m : ℤ, 0 ≤ m → a ^ m.toNat ≡ b ^ m.toNat [ZMOD n] := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. mun:divides-multiple e := n, a := n, x := 0
      have r128_1 : n ∣ n := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := n))
      have s1_1 : n ∣ n * 0 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := n) (a := n) (x := (0 : ℤ)) r128_1)
      -- 1.2. substitute
      have s1_2 : n ∣ a ^ 0 - b ^ 0 := by
        have c1 : n * 0 = a ^ 0 - b ^ 0 := by ring1
        have row1 : n ∣ a ^ 0 - b ^ 0 := Eq.subst (motive := (fun t : ℤ => n ∣ t)) c1 s1_1
        exact row1
      -- 1.3. def:congruent-mod, from 1.2
      have s1_3 : a ^ 0 ≡ b ^ 0 [ZMOD n] := ((Parley.Items.Stdlib.Divisibility.def_congruent_mod (n := n) (a := a ^ 0) (b := b ^ 0))).mpr s1_2
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s1_3
    | succ m hK hIH =>
      -- 1.4. thm:congruent-products, from H4, IH
      have s1_4 : a ^ m.toNat * a ≡ b ^ m.toNat * b [ZMOD n] := by exact (Parley.Proofs.Hammack.CongruentProducts.CongruentProducts.congruent_products (a := a ^ m.toNat) (b := b ^ m.toNat) (c := a) (d := b) (n := n) hH3 hIH hH4)
      -- 1.5. substitute
      have c1 : a ^ m.toNat * a = a ^ (m + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := a) (m := m) hK).symm
      have row1 : a ^ (m + 1).toNat ≡ b ^ m.toNat * b [ZMOD n] := Eq.subst (motive := (fun t : ℤ => t ≡ b ^ m.toNat * b [ZMOD n])) c1 s1_4
      have c2 : b ^ m.toNat * b = b ^ (m + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := b) (m := m) hK).symm
      have row2 : a ^ (m + 1).toNat ≡ b ^ (m + 1).toNat [ZMOD n] := Eq.subst (motive := (fun t : ℤ => a ^ (m + 1).toNat ≡ t [ZMOD n])) c2 row1
      exact row2
  -- 2. instantiate m := k in line 1
  exact (s1 k hH5)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentPower
