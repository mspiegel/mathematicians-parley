module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentSigns

lemma congruent_signs (n : ℤ) (hH1 : 0 < n) (hH2 : n > 2) (u : ℤ) (hH4 : u = 1 ∨ u = -1) (v : ℤ) (hH6 : v = 1 ∨ v = -1) (hH7 : u ≡ v [ZMOD n]) :
    u = v := by
  -- 1. mun:below-not-divisible, from H2
  have s1 : ¬ n ∣ (2 : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_below_not_divisible (n := n) hH1 (x := (2 : ℤ)) (by norm_num) hH2)
  -- 2. def:congruent-mod, from H7
  have s2 : n ∣ u - v := by exact ((Parley.Items.Stdlib.Divisibility.def_congruent_mod (n := n) (a := u) (b := v))).mp hH7
  -- 3. cases, from H4
  rcases hH4 with hC1 | hC2
  · skip
    -- 3.1. contradiction
    have s3_1 : v ≠ -1 := by
      intro hS1
      -- 3.1.1. substitute u = 1 (C1) into line 2
      have s3_1_1 : n ∣ 1 - v := Eq.subst (motive := (fun t : ℤ => n ∣ t - v)) hC1 s2
      -- 3.1.2. substitute v = −1 (S1) into line 3.1.1
      have s3_1_2 : n ∣ (1 - -1 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => n ∣ 1 - t)) hS1 s3_1_1; push_cast at hyp ⊢; exact_mod_cast hyp)
      -- 3.1.3. substitute 1 − (−1) = 2 (arithmetic) into line 3.1.2
      have s3_1_3 : n ∣ (2 : ℤ) := by
        have e_arith : (1 - -1 : ℤ) = 2 := by norm_num
        (have hyp := Eq.subst (motive := (fun t : ℤ => n ∣ t)) e_arith s3_1_2; push_cast at hyp ⊢; exact_mod_cast hyp)
      exact s1 s3_1_3
    -- 3.2. mun:disjunctive-syllogism, from H6, 3.1
    have s3_2 : v = 1 := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism (P := v = 1) (Q := v = -1) hH6 s3_1)
    -- 3.3. calculation
    calc u = 1 := hC1
      _ = v := s3_2.symm
  · skip
    -- 3.4. contradiction
    have s3_4 : v ≠ 1 := by
      intro hS2
      -- 3.4.1. def:congruent-mod, from H7
      have s3_4_1 : n ∣ v - u := by exact ((Parley.Items.Stdlib.Divisibility.def_congruent_mod (n := n) (a := v) (b := u))).mp hH7.symm
      -- 3.4.2. substitute v = 1 (S2) into line 3.4.1
      have s3_4_2 : n ∣ 1 - u := Eq.subst (motive := (fun t : ℤ => n ∣ t - u)) hS2 s3_4_1
      -- 3.4.3. substitute u = −1 (C2) into line 3.4.2
      have s3_4_3 : n ∣ (1 - -1 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => n ∣ 1 - t)) hC2 s3_4_2; push_cast at hyp ⊢; exact_mod_cast hyp)
      -- 3.4.4. substitute 1 − (−1) = 2 (arithmetic) into line 3.4.3
      have s3_4_4 : n ∣ (2 : ℤ) := by
        have e_arith : (1 - -1 : ℤ) = 2 := by norm_num
        (have hyp := Eq.subst (motive := (fun t : ℤ => n ∣ t)) e_arith s3_4_3; push_cast at hyp ⊢; exact_mod_cast hyp)
      exact s1 s3_4_4
    -- 3.5. mun:disjunctive-syllogism-left, from H6, 3.4
    have s3_5 : v = -1 := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := v = 1) (Q := v = -1) hH6 s3_4)
    -- 3.6. calculation
    calc u = -1 := hC2
      _ = v := s3_5.symm

end Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentSigns
