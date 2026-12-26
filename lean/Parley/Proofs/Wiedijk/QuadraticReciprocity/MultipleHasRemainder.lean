module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Basic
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleHasRemainder

lemma multiple_has_remainder (n : ℤ) (hH1 : 0 < n) (a : ℤ) (hH3 : (Int.gcd a n : ℤ) = 1) (x : ℤ) (hH4 : 0 < x) (hH5 : x < n) :
    a * x % n > 0 := by
  -- 1. mun:below-not-divisible, from H5
  have s1 : ¬ n ∣ x := by exact (Parley.Items.Stdlib.Divisibility.mun_below_not_divisible (n := n) hH1 (x := x) hH4 hH5)
  -- 2. contradiction
  have s2 : a * x % n ≠ 0 := by
    intro hS
    -- 2.1. mun:mod-congruent
    have s2_1 : a * x ≡ a * x % n [ZMOD n] := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_congruent (x := a * x) (n := n) hH1)
    -- 2.2. substitute (a·x) mod n = 0 (S) into line 2.1
    have s2_2 : a * x ≡ (0 : ℤ) [ZMOD n] := by (have hyp := Eq.subst (motive := (fun t : ℤ => a * x ≡ t [ZMOD n])) hS s2_1; push_cast at hyp ⊢; exact_mod_cast hyp)
    -- 2.3. def:congruent-mod, from 2.2
    have s2_3 : n ∣ a * x - 0 := by exact ((Parley.Items.Stdlib.Divisibility.def_congruent_mod (n := n) (a := a * x) (b := (0 : ℤ)))).mp s2_2
    -- 2.4. substitute
    have s2_4 : n ∣ x * a := by
      have c1 : a * x - 0 = x * a := by
        refine (show a * x - 0 = x * a ↔ a * x = x * a by simp only [sub_zero]).mpr ?_
        ring1
      have row1 : n ∣ x * a := Eq.subst (motive := (fun t : ℤ => n ∣ t)) c1 s2_3
      exact row1
    -- 2.5. thm:coprime-divides c := a, from H3, 2.4
    have s2_5 : n ∣ x := by exact (Parley.Items.Stdlib.Divisibility.thm_coprime_divides (x := x) (c := a) (n := n) hH1 s2_4 hH3)
    exact s1 s2_5
  -- 3. mun:mod-natural
  have s3 : 0 ≤ a * x % n := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_natural (a := a * x) (b := n) hH1)
  -- 4. inequalities, from 2, 3
  exact Or.elim (Ne.lt_or_gt s2) (fun h1 => by linarith only [s3, h1]) (fun h1 => by linarith only [s3, h1])

end Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleHasRemainder
