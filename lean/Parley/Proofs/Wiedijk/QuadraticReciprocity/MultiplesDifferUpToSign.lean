module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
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
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.MultiplesDifferUpToSign

lemma multiples_differ_up_to_sign (n : ℤ) (hH1 : 0 < n) (h : ℤ) (hH2 : 0 < h) (hH3 : n = 2 * h + 1) (a : ℤ) (hH5 : (Int.gcd a n : ℤ) = 1) (x : ℤ) (hH6 : x ∈ Finset.Icc (1 : ℤ) h) (y : ℤ) (hH7 : y ∈ Finset.Icc (1 : ℤ) h) (hH8 : a * x ≡ a * y [ZMOD n] ∨ a * x ≡ -(a * y) [ZMOD n]) :
    x = y := by
  -- 1. inequalities, from H6, H7
  have s1 : x + y ≤ h + h := by linarith only [(Finset.mem_Icc.mp hH6).2, (Finset.mem_Icc.mp hH7).2]
  -- 2. inequalities
  have s2 : h + h < 2 * h + 1 := by linarith
  -- 3. calculation
  have s3 : x + y < n := by
    calc x + y ≤ h + h := s1
      _ < 2 * h + 1 := s2
      _ = n := hH3.symm
  -- 4. mun:below-not-divisible x := x + y, from 3
  have s4 : ¬ n ∣ x + y := by exact (Parley.Items.Stdlib.Divisibility.mun_below_not_divisible (n := n) hH1 (x := x + y) (add_pos (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH6).1) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH7).1)) s3)
  -- 5. contradiction
  have s5 : ¬ a * x ≡ -(a * y) [ZMOD n] := by
    intro hS
    -- 5.1. def:congruent-mod, from S
    have s5_1 : n ∣ a * x - -(a * y) := by exact ((Parley.Items.Stdlib.Divisibility.def_congruent_mod (n := n) (a := a * x) (b := -(a * y)))).mp hS
    -- 5.2. substitute
    have s5_2 : n ∣ (x + y) * a := by
      have c1 : a * x - -(a * y) = (x + y) * a := by ring1
      have row1 : n ∣ (x + y) * a := Eq.subst (motive := (fun t : ℤ => n ∣ t)) c1 s5_1
      exact row1
    -- 5.3. thm:coprime-divides c := a, from H5, 5.2
    have s5_3 : n ∣ x + y := by exact (Parley.Items.Stdlib.Divisibility.thm_coprime_divides (x := x + y) (c := a) (n := n) hH1 s5_2 hH5)
    exact s4 s5_3
  -- 6. mun:disjunctive-syllogism, from H8, 5
  have s6 : a * x ≡ a * y [ZMOD n] := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism (P := a * x ≡ a * y [ZMOD n]) (Q := a * x ≡ -(a * y) [ZMOD n]) hH8 s5)
  -- 7. substitute
  have s7 : x * a ≡ y * a [ZMOD n] := by
    have c1 : a * x = x * a := by ring1
    have row1 : x * a ≡ a * y [ZMOD n] := Eq.subst (motive := (fun t : ℤ => t ≡ a * y [ZMOD n])) c1 s6
    have c2 : a * y = y * a := by ring1
    have row2 : x * a ≡ y * a [ZMOD n] := Eq.subst (motive := (fun t : ℤ => x * a ≡ t [ZMOD n])) c2 row1
    exact row2
  -- 8. thm:congruent-cancel c := a, from H5, 7
  have s8 : x ≡ y [ZMOD n] := by exact (Parley.Items.Stdlib.Divisibility.thm_congruent_cancel (x := x) (y := y) (c := a) (n := n) hH1 s7 hH5)
  -- 9. inequalities, from H2
  have s9 : h ≤ h + h := by linarith only [hH2]
  -- 10. calculation
  have s10 : h ≤ n - 1 := by
    calc h ≤ h + h := s9
      _ = n - 1 := by linear_combination (-1) * hH3
  -- 11. mun:range-inside, from 10
  have s11 : (Set.Icc (1 : ℤ) h : Set ℤ) ⊆ (Set.Icc (0 : ℤ) (n - 1) : Set ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_inside (a := (1 : ℤ)) (b := h) (c := (0 : ℤ)) (d := n - 1) (by norm_num) s10)
  -- 12. mun:in-subset, from H6, 11
  have s12 : x ∈ Finset.Icc (0 : ℤ) (n - 1) := by
    have hI : x ∈ Finset.Icc (0 : ℤ) (n - 1) := by (have hyp := ((Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (u := x) s11 (by simpa only [Finset.mem_Icc, Set.mem_Icc] using hH6))); simp only [Finset.mem_Icc]; exact hyp)
    exact hI
  -- 13. mun:in-subset, from H7, 11
  have s13 : y ∈ Finset.Icc (0 : ℤ) (n - 1) := by
    have hI : y ∈ Finset.Icc (0 : ℤ) (n - 1) := by (have hyp := ((Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (0 : ℤ) (n - 1) : Set ℤ)) (u := y) s11 (by simpa only [Finset.mem_Icc, Set.mem_Icc] using hH7))); simp only [Finset.mem_Icc]; exact hyp)
    exact hI
  -- 14. mun:congruent-in-range, from 8, 12, 13
  exact (Parley.Items.Stdlib.Divisibility.mun_congruent_in_range (n := n) hH1 (x := x) s12 (y := y) s13 s8)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.MultiplesDifferUpToSign
