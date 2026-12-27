module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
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
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.BarredRenamed

lemma barred_renamed (p : ℤ) (q : ℤ) (r : ℤ) (s : ℤ) (hH5 : (((((((8 : ℤ) ∣ p - 5 ∧ (8 : ℤ) ∣ q - 5) ∧ (4 : ℤ) ∣ r) ∧ (4 : ℤ) ∣ s) ∧ 2 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) = (p + q + r + s) ^ 2) ∧ p + q + r + s > 0) ∧ ¬ (∃ e : ℤ, 0 < e ∧ ((((Nat.Prime e.toNat ∧ e ∣ p) ∧ e ∣ q) ∧ e ∣ r) ∧ e ∣ s))) ∧ (∃ n : ℤ, 0 < n ∧ ((p = n ∨ p = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ a : ℤ, ∃ t : ℤ, (q ≡ v * a ^ 2 [ZMOD n] ∧ r ≡ v * t ^ 2 [ZMOD n]) ∧ s ≡ v * (a + t) ^ 2 [ZMOD n]))))) (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH10 : ((a = p ∧ b = q) ∧ c = r) ∧ d = s) :
    ((((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]))))) := by
  -- 1. substitute a = p (H10) into H5
  have s1 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ q - 5) ∧ (4 : ℤ) ∣ r) ∧ (4 : ℤ) ∣ s) ∧ 2 * (a ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) = (a + q + r + s) ^ 2) ∧ a + q + r + s > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ q) ∧ p ∣ r) ∧ p ∣ s))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ a : ℤ, ∃ t : ℤ, (q ≡ v * a ^ 2 [ZMOD n] ∧ r ≡ v * t ^ 2 [ZMOD n]) ∧ s ≡ v * (a + t) ^ 2 [ZMOD n])))) := by (have hyp := Eq.subst (motive := (fun u : ℤ => (((((((8 : ℤ) ∣ u - 5 ∧ (8 : ℤ) ∣ q - 5) ∧ (4 : ℤ) ∣ r) ∧ (4 : ℤ) ∣ s) ∧ 2 * (u ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) = (u + q + r + s) ^ 2) ∧ u + q + r + s > 0) ∧ ¬ (∃ e : ℤ, 0 < e ∧ ((((Nat.Prime e.toNat ∧ e ∣ u) ∧ e ∣ q) ∧ e ∣ r) ∧ e ∣ s))) ∧ (∃ n : ℤ, 0 < n ∧ ((u = n ∨ u = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ e : ℤ, ∃ t : ℤ, (q ≡ v * e ^ 2 [ZMOD n] ∧ r ≡ v * t ^ 2 [ZMOD n]) ∧ s ≡ v * (e + t) ^ 2 [ZMOD n])))))) hH10.1.1.1.symm hH5; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 2. substitute b = q (H10) into line 1
  have s2 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ r) ∧ (4 : ℤ) ∣ s) ∧ 2 * (a ^ 2 + b ^ 2 + r ^ 2 + s ^ 2) = (a + b + r + s) ^ 2) ∧ a + b + r + s > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ r) ∧ p ∣ s))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ a : ℤ, ∃ t : ℤ, (b ≡ v * a ^ 2 [ZMOD n] ∧ r ≡ v * t ^ 2 [ZMOD n]) ∧ s ≡ v * (a + t) ^ 2 [ZMOD n])))) := by (have hyp := Eq.subst (motive := (fun u : ℤ => (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ u - 5) ∧ (4 : ℤ) ∣ r) ∧ (4 : ℤ) ∣ s) ∧ 2 * (a ^ 2 + u ^ 2 + r ^ 2 + s ^ 2) = (a + u + r + s) ^ 2) ∧ a + u + r + s > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ u) ∧ p ∣ r) ∧ p ∣ s))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ e : ℤ, ∃ t : ℤ, (u ≡ v * e ^ 2 [ZMOD n] ∧ r ≡ v * t ^ 2 [ZMOD n]) ∧ s ≡ v * (e + t) ^ 2 [ZMOD n])))))) hH10.1.1.2.symm s1; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 3. substitute c = r (H10) into line 2
  have s3 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ s) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + s ^ 2) = (a + b + c + s) ^ 2) ∧ a + b + c + s > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ s))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ a : ℤ, ∃ t : ℤ, (b ≡ v * a ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ s ≡ v * (a + t) ^ 2 [ZMOD n])))) := by (have hyp := Eq.subst (motive := (fun u : ℤ => (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ u) ∧ (4 : ℤ) ∣ s) ∧ 2 * (a ^ 2 + b ^ 2 + u ^ 2 + s ^ 2) = (a + b + u + s) ^ 2) ∧ a + b + u + s > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ u) ∧ p ∣ s))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ e : ℤ, ∃ t : ℤ, (b ≡ v * e ^ 2 [ZMOD n] ∧ u ≡ v * t ^ 2 [ZMOD n]) ∧ s ≡ v * (e + t) ^ 2 [ZMOD n])))))) hH10.1.2.symm s2; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 4. substitute d = s (H10) into line 3
  (have hyp := Eq.subst (motive := (fun u : ℤ => (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ u) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + u ^ 2) = (a + b + c + u) ^ 2) ∧ a + b + c + u > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ u))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ e : ℤ, ∃ t : ℤ, (b ≡ v * e ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ u ≡ v * (e + t) ^ 2 [ZMOD n])))))) hH10.2.symm s3; push_cast at hyp ⊢; exact_mod_cast hyp)

end Parley.Proofs.Annals.CirclePacking.BarredRenamed
