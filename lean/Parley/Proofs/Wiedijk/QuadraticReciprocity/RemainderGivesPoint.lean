module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.RemainderGivesPoint

lemma remainder_gives_point (p : ℤ) (hH1 : 0 < p) (q : ℤ) (hH2 : 0 < q) (h : ℤ) (hH3 : 0 < h) (k : ℤ) (hH4 : 0 < k) (hH5 : p = 2 * h + 1) (hH6 : q = 2 * k + 1) (x : ℤ) (hH7 : x ∈ Finset.Icc (1 : ℤ) h) (hH8 : 2 * (q * x % p) > p) :
    (∃ y : ℤ, y ∈ Finset.Icc 1 k ∧ (-p < 2 * (q * x - p * y) ∧ q * x - p * y < 0)) := by
  -- 1. mun:mod-less
  have s1 : q * x % p < p := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_less (a := q * x) (b := p) hH1)
  -- 2. mun:mod-remainder r := (q·x) mod p, from 1
  have s2 : ∃ s : ℤ, s * p + q * x % p = q * x := by exact ((Parley.Items.Stdlib.Divisibility.mun_mod_remainder (a := q * x) (m := p) hH1 (r := q * x % p) (Int.emod_nonneg _ (ne_of_gt (hH1))) s1)).mp rfl
  -- 3. obtain s from line 2
  obtain ⟨s, s3⟩ := s2
  -- 4. calculation
  have s4 : q * x - p * (s + 1) = q * x % p - p := by
    calc q * x - p * (s + 1) = s * p + q * x % p - p * (s + 1) := congrArg (fun t : ℤ => t - p * (s + 1)) s3.symm
      _ = q * x % p - p := by ring1
  -- 5. inequalities
  have s5 : q * x % p - p < 0 := by linarith only [s1]
  -- 6. substitute q·x − p·(s + 1) = (q·x) mod p − p (line 4) into line 5
  have s6 : q * x - p * (s + 1) < 0 := Eq.subst (motive := (fun t : ℤ => t < 0)) s4.symm s5
  -- 7. inequalities
  have s7 : -p < 2 * (q * x % p - p) := by linarith only [hH8]
  -- 8. substitute q·x − p·(s + 1) = (q·x) mod p − p (line 4) into line 7
  have s8 : -p < 2 * (q * x - p * (s + 1)) := Eq.subst (motive := (fun t : ℤ => -p < 2 * t)) s4.symm s7
  -- 9. mun:product-positive, from H2
  have r1596_1 : x > 0 := by linarith only [(Finset.mem_Icc.mp hH7).1]
  have s9 : 0 < q * x := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := q) (y := x) hH2 r1596_1)
  -- 10. inequalities
  have s10 : q * x < p * (s + 1) := by linarith only [s6]
  -- 11. transitivity, from 9, 10
  have s11 : 0 < p * (s + 1) := by exact lt_trans s9 s10
  -- 12. mun:factor-positive, from 11
  have r1608_1 : p ≥ 0 := by linarith only [hH1]
  have s12 : 0 < s + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_factor_positive (a := p) (b := s + 1) r1608_1 s11)
  -- 13. mun:integer-step, from 12
  have s13 : 0 + 1 ≤ s + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (0 : ℤ)) (n := s + 1) s12)
  -- 14. inequalities
  have s14 : 2 * (p * (s + 1)) < 2 * (q * x) + p := by linarith only [s8]
  -- 15. mun:multiply-le, from H2, H7
  have s15 : q * x ≤ q * h := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := x) (y := h) (c := q) (Finset.mem_Icc.mp hH7).2 hH2)
  -- 16. inequalities
  have s16 : 2 * (q * x) + p ≤ q * (2 * h) + p := by linarith only [s15]
  -- 17. inequalities
  have s17 : 2 * h < 2 * h + 1 := by linarith
  -- 18. substitute p = 2·h + 1 (H5) into line 17
  have s18 : 2 * h < p := Eq.subst (motive := (fun t : ℤ => 2 * h < t)) hH5.symm s17
  -- 19. mun:less-scaled, from H2, 18
  have s19 : q * (2 * h) < q * p := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := 2 * h) (y := p) (c := q) hH2)).mp s18
  -- 20. inequalities
  have s20 : q * (2 * h) + p < q * p + p := by linarith only [s19]
  -- 21. algebra
  have s21 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring1
  -- 22. substitute q = 2·k + 1 (H6) into line 21
  have s22 : q + 1 = 2 * (k + 1) := Eq.subst (motive := (fun t : ℤ => t + 1 = 2 * (k + 1))) hH6.symm s21
  -- 23. calculation
  have s23 : 2 * (p * (s + 1)) < 2 * (p * (k + 1)) := by
    calc 2 * (p * (s + 1)) < 2 * (q * x) + p := s14
      _ ≤ q * (2 * h) + p := s16
      _ < q * p + p := s20
      _ = p * (q + 1) := by ring1
      _ = p * (2 * (k + 1)) := congrArg (fun t : ℤ => p * t) s22
      _ = 2 * (p * (k + 1)) := by ring1
  -- 24. inequalities
  have s24 : p * (s + 1) < p * (k + 1) := by linarith only [s23]
  -- 25. mun:less-scaled, from H1, 24
  have s25 : s + 1 < k + 1 := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := s + 1) (y := k + 1) (c := p) hH1)).mpr s24
  -- 26. mun:integer-step, from 25
  have s26 : s + 1 + 1 ≤ k + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := s + 1) (n := k + 1) s25)
  -- 27. inequalities
  have s27 : s + 1 ≤ k := by linarith only [s26]
  -- 28. inequalities
  have s28 : 1 ≤ s + 1 := by linarith only [(show 1 ≤ s + 1 by simpa only [zero_add] using s13)]
  -- 29. def:range-between, from 27, 28
  have s29 : s + 1 ∈ Finset.Icc (1 : ℤ) k := ((Parley.Items.Stdlib.Sums.def_range_between (k := s + 1) (a := (1 : ℤ)) (b := k))).mpr ⟨s28, s27⟩
  -- 30. exhibit, from 6, 8, 29
  exact ⟨s + 1, s29, ⟨s8, s6⟩⟩

end Parley.Proofs.Wiedijk.QuadraticReciprocity.RemainderGivesPoint
