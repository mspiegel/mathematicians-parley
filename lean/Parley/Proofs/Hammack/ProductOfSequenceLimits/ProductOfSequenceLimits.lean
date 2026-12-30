module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sequences
public import Parley.Proofs.Hammack.ProductOfSequenceLimits.BoundedTimesSmall
public import Parley.Proofs.Wiedijk.TriangleInequality.TriangleInequality

/-! Written from proofs/hammack/product-of-sequence-limits.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ProductOfSequenceLimits.ProductOfSequenceLimits

theorem product_of_sequence_limits (a : ℤ → ℝ) (b : ℤ → ℝ) (L : ℝ) (M : ℝ) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε))) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - M) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ c : ℤ, 0 < c → c ≥ N → abs (a c * b c - L * M) < ε))) := by
  -- 1. mun:abs-nonneg x := L
  have s1 : abs L ≥ 0 := by
    have hI : abs L ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (L : ℂ))))
    exact hI
  set! s : ℝ := abs L + 1 with hD1
  -- 2. inequalities, from D1, 1
  have s2 : s > 0 := by linarith only [s1, hD1]
  -- 3. mun:abs-nonneg x := M
  have s3 : abs M ≥ 0 := by
    have hI : abs M ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (M : ℂ))))
    exact hI
  set! t : ℝ := abs M + 1 with hD2
  -- 4. inequalities, from D2, 3
  have s4 : t > 0 := by linarith only [s3, hD2]
  -- 5. inequalities
  have s5 : abs M < abs M + 1 := by linarith
  -- 6. substitute t = |M| + 1 (D2) into line 5
  have s6 : abs M < t := Eq.subst (motive := (fun u : ℝ => abs M < u)) hD2.symm s5
  -- 7. proof
  have s7 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n * b n - L * M) < ε)) := by
    intro ε
    intro hA1
    -- 7.1. inequalities
    have s7_1 : 2 * s > 0 := by linarith only [s2]
    -- 7.2. inequalities
    have s7_2 : 2 * s ≠ 0 := ne_of_gt (by linarith only [s7_1])
    -- 7.3. mun:quotient-positive x := ε, y := 2·s, from A1, 7.1
    have s7_3 : ε / (2 * s) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := 2 * s) hA1 s7_1)
    -- 7.4. inequalities
    have s7_4 : 2 * t > 0 := by linarith only [s4]
    -- 7.5. inequalities
    have s7_5 : 2 * t ≠ 0 := ne_of_gt (by linarith only [s7_4])
    -- 7.6. mun:quotient-positive x := ε, y := 2·t, from A1, 7.4
    have s7_6 : ε / (2 * t) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := 2 * t) hA1 s7_4)
    have r134_1 : 2 * t ≠ 0 := by exact s7_5
    set! m : ℝ := min 1 (ε / (2 * t)) with hD3
    -- 7.7. mun:lt-min z := 0, x := 1, y := ε/(2·t), from 7.6
    have r139_1 : t > 0 := by exact s4
    have s7_7 : 0 < min 1 (ε / (2 * t)) := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := (1 : ℝ)) (y := ε / (2 * t)))).mpr ⟨by norm_num, s7_6⟩
    -- 7.8. inequalities, from D3, 7.7
    have s7_8 : m > 0 := by linarith only [s7_7, hD3]
    -- 7.9. def:sequence-limit x := a, from H5
    have s7_9 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε)) := hH5
    -- 7.10. def:sequence-limit x := b, L := M, from H6
    have s7_10 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - M) < ε)) := hH6
    -- 7.11. instantiate ε := m in line 7.9, from 7.8
    have s7_11 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < m) := by exact (s7_9 m s7_8)
    -- 7.12. instantiate ε := ε/(2·s) in line 7.10, from 7.3
    have r155_1 : s > 0 := by exact s2
    have s7_12 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - M) < ε / (2 * s)) := by exact (s7_10 (ε / (2 * s)) s7_3)
    -- 7.13. obtain P from line 7.11
    obtain ⟨P, s7_13a, s7_13b⟩ := s7_11
    -- 7.14. obtain Q from line 7.12
    obtain ⟨Q, s7_14a, s7_14b⟩ := s7_12
    -- 7.15. inequalities, from 7.14
    have s7_15 : Q > 0 := by linarith only [s7_14a]
    -- 7.16. inequalities
    have s7_16 : P + Q ≥ P := by linarith only [s7_15]
    -- 7.17. inequalities, from 7.13
    have s7_17 : P > 0 := by linarith only [s7_13a]
    -- 7.18. inequalities
    have s7_18 : P + Q ≥ Q := by linarith only [s7_17]
    -- 7.19. proof
    have s7_19 : ∀ n : ℤ, 0 < n → n ≥ P + Q → abs (a n * b n - L * M) < ε := by
      intro n hK2
      intro hA2
      -- 7.19.1. transitivity, from A2, 7.16
      have s7_19_1 : n ≥ P := by exact le_trans s7_16 hA2
      -- 7.19.2. transitivity, from A2, 7.18
      have s7_19_2 : n ≥ Q := by exact le_trans s7_18 hA2
      -- 7.19.3. instantiate n := n in line 7.13, from 7.19.1
      have s7_19_3 : abs (a n - L) < m := by exact (s7_13b n hK2 s7_19_1)
      -- 7.19.4. instantiate n := n in line 7.14, from 7.19.2
      have r197_1 : s > 0 := by exact s2
      have s7_19_4 : abs (b n - M) < ε / (2 * s) := by exact (s7_14b n hK2 s7_19_2)
      -- 7.19.5. mun:lt-min z := |a(n) − L|, x := 1, y := ε/(2·t), from D3, 7.19.3
      have r201_1 : t > 0 := by exact s4
      have s7_19_5 : abs (a n - L) < 1 ∧ abs (a n - L) < ε / (2 * t) := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (a n - L)) (x := (1 : ℝ)) (y := ε / (2 * t)))).mp s7_19_3).1, by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (a n - L)) (x := (1 : ℝ)) (y := ε / (2 * t)))).mp s7_19_3).2⟩
      -- 7.19.6. algebra
      have s7_19_6 : a n - L + L = a n := by ring1
      -- 7.19.7. calculation
      have s7_19_7 : abs (a n) ≤ abs (a n - L) + abs L := by
        calc abs (a n) = abs (a n - L + L) := congrArg (fun u : ℝ => abs u) s7_19_6.symm
          _ ≤ abs (a n - L) + abs L := by exact (Parley.Proofs.Wiedijk.TriangleInequality.TriangleInequality.triangle_inequality (a := a n - L) (b := L))
      -- 7.19.8. inequalities
      have s7_19_8 : abs (a n - L) + abs L < abs L + 1 := by linarith only [s7_19_5.1]
      -- 7.19.9. transitivity, from 7.19.7, 7.19.8
      have s7_19_9 : abs (a n) < abs L + 1 := by exact lt_of_le_of_lt s7_19_7 s7_19_8
      -- 7.19.10. substitute s = |L| + 1 (D1) into line 7.19.9
      have s7_19_10 : abs (a n) < s := Eq.subst (motive := (fun u : ℝ => abs (a n) < u)) hD1.symm s7_19_9
      -- 7.19.11. calculation
      have r230_3 : 2 * s ≠ 0 := by exact s7_2
      have s7_19_11 : abs (a n * (b n - M)) < ε / 2 := by
        calc abs (a n * (b n - M)) < s * (ε / (2 * s)) := by exact (Parley.Proofs.Hammack.ProductOfSequenceLimits.BoundedTimesSmall.bounded_times_small (C := a n) (u := b n - M) (K := s) (d := ε / (2 * s)) s2 s7_19_10 s7_19_4)
          _ = ε / 2 := by have hz1 : s ≠ 0 := right_ne_zero_of_mul r230_3; field
      -- 7.19.12. calculation
      have r238_2 : 2 * t ≠ 0 := by exact s7_5
      have s7_19_12 : abs (M * (a n - L)) < ε / 2 := by
        calc abs (M * (a n - L)) < t * (ε / (2 * t)) := by exact (Parley.Proofs.Hammack.ProductOfSequenceLimits.BoundedTimesSmall.bounded_times_small (C := M) (u := a n - L) (K := t) (d := ε / (2 * t)) s4 s6 s7_19_5.2)
          _ = ε / 2 := by have hz1 : t ≠ 0 := right_ne_zero_of_mul r238_2; field
      -- 7.19.13. algebra
      have s7_19_13 : a n * b n - L * M = a n * (b n - M) + M * (a n - L) := by ring1
      -- 7.19.14. inequalities, from 7.19.11, 7.19.12
      have s7_19_14 : abs (a n * (b n - M)) + abs (M * (a n - L)) < ε / 2 + ε / 2 := by linarith only [s7_19_11, s7_19_12]
      -- 7.19.15. calculation
      calc abs (a n * b n - L * M) = abs (a n * (b n - M) + M * (a n - L)) := congrArg (fun u : ℝ => abs u) s7_19_13
        _ ≤ abs (a n * (b n - M)) + abs (M * (a n - L)) := by exact (Parley.Proofs.Wiedijk.TriangleInequality.TriangleInequality.triangle_inequality (a := a n * (b n - M)) (b := M * (a n - L)))
        _ < ε / 2 + ε / 2 := s7_19_14
        _ = ε := by ring1
    -- 7.20. exhibit, from 7.19
    exact ⟨P + Q, add_pos (s7_13a) (s7_14a), s7_19⟩
  -- 8. def:sequence-limit x := (n ∈ ℕ ↦ a(n)·b(n)), L := L·M, from 7
  exact s7

end Parley.Proofs.Hammack.ProductOfSequenceLimits.ProductOfSequenceLimits
