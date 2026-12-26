module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.AtMostHalf
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleHasRemainder
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.MultiplesDifferUpToSign
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SameUpToSign

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.NearestMultipleOneToOne

theorem nearest_multiple_one_to_one (n : ℤ) (hH1 : 0 < n) (h : ℤ) (hH2 : 0 < h) (hH3 : n = 2 * h + 1) (a : ℤ) (hH5 : (Int.gcd a n : ℤ) = 1) (g : ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) h → g x = @ite _ (2 * (a * x % n) > n) (Classical.propDecidable (2 * (a * x % n) > n)) (n - a * x % n) (a * x % n)) :
    (Set.MapsTo g (Set.Icc (1 : ℤ) h : Set ℤ) (Set.Icc (1 : ℤ) h : Set ℤ) ∧ Set.InjOn g (Set.Icc (1 : ℤ) h : Set ℤ)) := by
  -- 1. inequalities, from H2
  have s1 : h < 2 * h + 1 := by linarith only [hH2]
  -- 2. substitute n = 2·h + 1 (H3) into line 1
  have s2 : h < n := Eq.subst (motive := (fun t : ℤ => h < t)) hH3.symm s1
  -- 3. proof
  have s3 : ∀ x : ℤ, x ∈ Finset.Icc 1 h → g x ∈ Finset.Icc (1 : ℤ) h := by
    intro x hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 3.1. calculation
    have s3_1 : x < n := by
      calc x ≤ h := (Finset.mem_Icc.mp hK1).2
        _ < n := s2
    -- 3.2. lem:multiple-has-remainder, from H5, 3.1
    have s3_2 : a * x % n > 0 := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleHasRemainder.multiple_has_remainder (n := n) hH1 (a := a) hH5 (x := x) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hK1).1) s3_1)
    -- 3.3. axi:excluded-middle P := 2·((a·x) mod n) > n
    have s3_3 : 2 * (a * x % n) > n ∨ ¬ 2 * (a * x % n) > n := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := 2 * (a * x % n) > n))
    -- 3.4. cases, from 3.3
    rcases s3_3 with hC1 | hC2
    · skip
      -- 3.4.1. D1, from C1, K1
      have s3_4_1 : g x = n - a * x % n := by simp (disch := omega) only [hD1 _ hK1, ↓ite_eq_left hC1]
      -- 3.4.2. inequalities
      have s3_4_2 : 2 * (n - a * x % n) < n := by linarith only [hC1]
      -- 3.4.3. substitute n = 2·h + 1 (H3) into line 3.4.2
      have s3_4_3 : 2 * (n - a * x % n) < 2 * h + 1 := Eq.subst (motive := (fun t : ℤ => 2 * (n - a * x % n) < t)) hH3 s3_4_2
      -- 3.4.4. lem:at-most-half m := n − (a·x) mod n
      have r807_1 : 2 * (n - a * x % n) ≤ 2 * h + 1 := by linarith only [s3_4_3]
      have s3_4_4 : n - a * x % n ≤ h := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.AtMostHalf.at_most_half (h := h) (m := n - a * x % n) r807_1)
      -- 3.4.5. mun:mod-less
      have s3_4_5 : a * x % n < n := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_less (a := a * x) (b := n) hH1)
      -- 3.4.6. mun:integer-step m := (a·x) mod n, from 3.4.5
      have s3_4_6 : a * x % n + 1 ≤ n := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := a * x % n) (n := n) s3_4_5)
      -- 3.4.7. inequalities
      have s3_4_7 : 1 ≤ n - a * x % n := by linarith only [s3_4_6]
      -- 3.4.8. def:range-between k := n − (a·x) mod n, a := 1, b := h, from 3.4.4, 3.4.7
      have s3_4_8 : n - a * x % n ∈ Finset.Icc (1 : ℤ) h := ((Parley.Items.Stdlib.Sums.def_range_between (k := n - a * x % n) (a := (1 : ℤ)) (b := h))).mpr ⟨s3_4_7, s3_4_4⟩
      -- 3.4.9. substitute g(x) = n − (a·x) mod n (line 3.4.1) into line 3.4.8
      exact Eq.subst (motive := (fun t : ℤ => t ∈ Finset.Icc (1 : ℤ) h)) s3_4_1.symm s3_4_8
    · skip
      -- 3.4.10. D1, from C2, K1
      have s3_4_10 : g x = a * x % n := by simp (disch := omega) only [hD1 _ hK1, ↓ite_eq_right hC2]
      -- 3.4.11. inequalities, from C2
      have s3_4_11 : 2 * (a * x % n) ≤ n := by linarith only [hC2]
      -- 3.4.12. calculation
      have s3_4_12 : 2 * (a * x % n) ≤ 2 * h + 1 := by
        calc 2 * (a * x % n) ≤ n := s3_4_11
          _ = 2 * h + 1 := hH3
      -- 3.4.13. lem:at-most-half m := (a·x) mod n, from 3.4.12
      have s3_4_13 : a * x % n ≤ h := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.AtMostHalf.at_most_half (h := h) (m := a * x % n) s3_4_12)
      -- 3.4.14. mun:pos-int-nat m := (a·x) mod n, from 3.2
      have s3_4_14 : 0 < a * x % n := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := a * x % n) s3_2)
      -- 3.4.15. def:range-between k := (a·x) mod n, a := 1, b := h, from 3.4.13, 3.4.14
      have s3_4_15 : a * x % n ∈ Finset.Icc (1 : ℤ) h := ((Parley.Items.Stdlib.Sums.def_range_between (k := a * x % n) (a := (1 : ℤ)) (b := h))).mpr ⟨s3_4_14, s3_4_13⟩
      -- 3.4.16. substitute g(x) = (a·x) mod n (line 3.4.10) into line 3.4.15
      exact Eq.subst (motive := (fun t : ℤ => t ∈ Finset.Icc (1 : ℤ) h)) s3_4_10.symm s3_4_15
  -- 4. lem:multiple-up-to-sign, from D1
  have s4a : ∀ x : ℤ, x ∈ Finset.Icc 1 h → 2 * (a * x % n) > n → a * x ≡ -1 * g x [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign.multiple_up_to_sign (n := n) hH1 (h := h) hH2 (a := a) (g := g) hD1).1
  have s4b : ∀ x : ℤ, x ∈ Finset.Icc 1 h → ¬ 2 * (a * x % n) > n → a * x ≡ g x [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign.multiple_up_to_sign (n := n) hH1 (h := h) hH2 (a := a) (g := g) hD1).2
  -- 5. proof
  have s5 : ∀ x : ℤ, x ∈ Finset.Icc 1 h → a * x ≡ g x [ZMOD n] ∨ a * x ≡ -1 * g x [ZMOD n] := by
    intro x hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 5.1. axi:excluded-middle P := 2·((a·x) mod n) > n
    have s5_1 : 2 * (a * x % n) > n ∨ ¬ 2 * (a * x % n) > n := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := 2 * (a * x % n) > n))
    -- 5.2. cases, from 5.1
    rcases s5_1 with hC1 | hC2
    · skip
      -- 5.2.1. instantiate x := x in line 4, from C1, K2
      have s5_2_1 : a * x ≡ -1 * g x [ZMOD n] := by exact (s4a x hK2 hC1)
      -- 5.2.2. mun:or-right, from 5.2.1
      exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := a * x ≡ g x [ZMOD n]) (Q := a * x ≡ -1 * g x [ZMOD n]) s5_2_1)
    · skip
      -- 5.2.3. instantiate x := x in line 4, from C2, K2
      have s5_2_3 : a * x ≡ g x [ZMOD n] := by exact (s4b x hK2 hC2)
      -- 5.2.4. mun:or-left, from 5.2.3
      exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := a * x ≡ g x [ZMOD n]) (Q := a * x ≡ -1 * g x [ZMOD n]) s5_2_3)
  -- 6. proof
  have s6 : ∀ s : ℤ, s ∈ Finset.Icc 1 h → (∀ t : ℤ, t ∈ Finset.Icc 1 h → g s = g t → s = t) := by
    intro s hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    intro t hK4
    have hK4_bounds := Finset.mem_Icc.mp hK4
    intro hA1
    -- 6.1. instantiate x := t in line 3, from K4
    have s6_1 : g t ∈ Finset.Icc (1 : ℤ) h := by exact (s3 t hK4)
    -- 6.2. instantiate x := t in line 5, from K4
    have s6_2 : a * t ≡ g t [ZMOD n] ∨ a * t ≡ -1 * g t [ZMOD n] := by exact (s5 t hK4)
    -- 6.3. instantiate x := s in line 5, from K3
    have s6_3 : a * s ≡ g s [ZMOD n] ∨ a * s ≡ -1 * g s [ZMOD n] := by exact (s5 s hK3)
    -- 6.4. substitute g(s) = g(t) (A1) into line 6.3
    have s6_4 : a * s ≡ g t [ZMOD n] ∨ a * s ≡ -1 * g t [ZMOD n] := Eq.subst (motive := (fun u : ℤ => a * s ≡ u [ZMOD n] ∨ a * s ≡ -1 * u [ZMOD n])) hA1 s6_3
    -- 6.5. lem:same-up-to-sign d := g(t), from 6.1, 6.2, 6.4
    have s6_5 : a * s ≡ a * t [ZMOD n] ∨ a * s ≡ -(a * t) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SameUpToSign.same_up_to_sign (n := n) hH1 (u := a * s) (v := a * t) (d := g t) s6_4 s6_2)
    -- 6.6. lem:multiples-differ-up-to-sign x := s, y := t, from H3, H5, K3, K4, 6.5
    exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MultiplesDifferUpToSign.multiples_differ_up_to_sign (n := n) hH1 (h := h) hH2 hH3 (a := a) hH5 (x := s) hK3 (y := t) hK4 s6_5)
  -- 7. mun:function-into, from 3
  have s7 : Set.MapsTo g (Set.Icc (1 : ℤ) h : Set ℤ) (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s3))
  -- 8. def:one-to-one, from 6, 7
  exact ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (f := g) s7)).mpr ⟨s7, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s6⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.NearestMultipleOneToOne
