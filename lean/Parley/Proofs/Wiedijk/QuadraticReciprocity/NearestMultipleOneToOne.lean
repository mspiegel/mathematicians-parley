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

theorem nearest_multiple_one_to_one (n : ℤ) (hH1 : 0 < n) (h : ℤ) (hH2 : 0 < h) (hH3 : n = 2 * h + 1) (a : ℤ) (hH5 : (Int.gcd a n : ℤ) = 1) (g : ℤ → ℤ) (hD1 : ∀ x : ℤ, x ∈ Finset.Icc (1 : ℤ) h → g x = @ite _ (n < 2 * (a * x % n)) (Classical.propDecidable (n < 2 * (a * x % n))) (n - a * x % n) (a * x % n)) :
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
    -- 3.3. axi:excluded-middle P := n < 2·((a·x) mod n)
    have s3_3 : n < 2 * (a * x % n) ∨ ¬ n < 2 * (a * x % n) := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := n < 2 * (a * x % n)))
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
      have r1049_1 : 2 * (n - a * x % n) ≤ 2 * h + 1 := by linarith only [s3_4_3]
      have s3_4_4 : n - a * x % n ≤ h := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.AtMostHalf.at_most_half (h := h) (m := n - a * x % n) r1049_1)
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
  have s4a : ∀ x : ℤ, x ∈ Finset.Icc 1 h → n < 2 * (a * x % n) → a * x ≡ -1 * g x [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign.multiple_up_to_sign (n := n) hH1 (h := h) hH2 (a := a) (g := g) hD1).1
  have s4b : ∀ x : ℤ, x ∈ Finset.Icc 1 h → ¬ n < 2 * (a * x % n) → a * x ≡ g x [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MultipleUpToSign.multiple_up_to_sign (n := n) hH1 (h := h) hH2 (a := a) (g := g) hD1).2
  -- 5. proof
  have s5 : ∀ s : ℤ, s ∈ Finset.Icc 1 h → (∀ t : ℤ, t ∈ Finset.Icc 1 h → g s = g t → s = t) := by
    intro s hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    intro t hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    intro hA1
    -- 5.1. instantiate x := t in line 3, from K3
    have s5_1 : g t ∈ Finset.Icc (1 : ℤ) h := by exact (s3 t hK3)
    -- 5.2. axi:excluded-middle P := n < 2·((a·s) mod n)
    have s5_2 : n < 2 * (a * s % n) ∨ ¬ n < 2 * (a * s % n) := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := n < 2 * (a * s % n)))
    -- 5.3. axi:excluded-middle P := n < 2·((a·t) mod n)
    have s5_3 : n < 2 * (a * t % n) ∨ ¬ n < 2 * (a * t % n) := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := n < 2 * (a * t % n)))
    -- 5.4. cases, from 5.3
    have s5_4 : a * t ≡ g t [ZMOD n] ∨ a * t ≡ -1 * g t [ZMOD n] := by
      rcases s5_3 with hC1 | hC2
      · skip
        -- 5.4.1. instantiate x := t in line 4, from C1, K3
        have s5_4_1 : a * t ≡ -1 * g t [ZMOD n] := by exact (s4a t hK3 hC1)
        -- 5.4.2. mun:or-right, from 5.4.1
        exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := a * t ≡ g t [ZMOD n]) (Q := a * t ≡ -1 * g t [ZMOD n]) s5_4_1)
      · skip
        -- 5.4.3. instantiate x := t in line 4, from C2, K3
        have s5_4_3 : a * t ≡ g t [ZMOD n] := by exact (s4b t hK3 hC2)
        -- 5.4.4. mun:or-left, from 5.4.3
        exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := a * t ≡ g t [ZMOD n]) (Q := a * t ≡ -1 * g t [ZMOD n]) s5_4_3)
    -- 5.5. cases, from 5.2
    have s5_5 : a * s ≡ g t [ZMOD n] ∨ a * s ≡ -1 * g t [ZMOD n] := by
      rcases s5_2 with hC3 | hC4
      · skip
        -- 5.5.1. instantiate x := s in line 4, from C3, K2
        have s5_5_1 : a * s ≡ -1 * g s [ZMOD n] := by exact (s4a s hK2 hC3)
        -- 5.5.2. substitute g(s) = g(t) (A1) into line 5.5.1
        have s5_5_2 : a * s ≡ -1 * g t [ZMOD n] := Eq.subst (motive := (fun u : ℤ => a * s ≡ -1 * u [ZMOD n])) hA1 s5_5_1
        -- 5.5.3. mun:or-right, from 5.5.2
        exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := a * s ≡ g t [ZMOD n]) (Q := a * s ≡ -1 * g t [ZMOD n]) s5_5_2)
      · skip
        -- 5.5.4. instantiate x := s in line 4, from C4, K2
        have s5_5_4 : a * s ≡ g s [ZMOD n] := by exact (s4b s hK2 hC4)
        -- 5.5.5. substitute g(s) = g(t) (A1) into line 5.5.4
        have s5_5_5 : a * s ≡ g t [ZMOD n] := Eq.subst (motive := (fun u : ℤ => a * s ≡ u [ZMOD n])) hA1 s5_5_4
        -- 5.5.6. mun:or-left, from 5.5.5
        exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := a * s ≡ g t [ZMOD n]) (Q := a * s ≡ -1 * g t [ZMOD n]) s5_5_5)
    -- 5.6. lem:same-up-to-sign d := g(t), from 5.1, 5.4, 5.5
    have s5_6 : a * s ≡ a * t [ZMOD n] ∨ a * s ≡ -(a * t) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SameUpToSign.same_up_to_sign (n := n) hH1 (u := a * s) (v := a * t) (d := g t) s5_5 s5_4)
    -- 5.7. lem:multiples-differ-up-to-sign x := s, y := t, from H3, H5, K2, K3, 5.6
    exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.MultiplesDifferUpToSign.multiples_differ_up_to_sign (n := n) hH1 (h := h) hH2 hH3 (a := a) hH5 (x := s) hK2 (y := t) hK3 s5_6)
  -- 6. mun:function-into, from 3
  have s6 : Set.MapsTo g (Set.Icc (1 : ℤ) h : Set ℤ) (Set.Icc (1 : ℤ) h : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s3))
  -- 7. def:one-to-one, from 5, 6
  exact ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.Icc (1 : ℤ) h : Set ℤ)) (Y := (Set.Icc (1 : ℤ) h : Set ℤ)) (f := g) s6)).mpr ⟨s6, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s5⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.NearestMultipleOneToOne
