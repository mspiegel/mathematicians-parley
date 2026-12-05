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
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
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
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Hammack.ProductOfSequenceLimits.BoundedTimesSmall
public import Parley.Proofs.Wiedijk.TriangleInequality.TriangleInequality

/-! Written from proofs/hammack/product-of-sequence-limits.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ProductOfSequenceLimits.ProductOfSequenceLimits

theorem product_of_sequence_limits (a : ℤ → ℝ) (b : ℤ → ℝ) (L : ℝ) (M : ℝ) (hH5 : Filter.Tendsto (fun n : ℤ => (a n : ℝ)) Filter.atTop (nhds L)) (hH6 : Filter.Tendsto (fun n : ℤ => (b n : ℝ)) Filter.atTop (nhds M)) :
    Filter.Tendsto (fun n : ℤ => (a n * b n : ℝ)) Filter.atTop (nhds (L * M)) := by
  -- 1. mun:abs-nonneg x := L
  have s1 : abs L ≥ 0 := by
    have hI : 0 ≤ abs L := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (L : ℂ))))
    exact hI
  set s : ℝ := abs L + 1 with hD1
  -- 2. inequalities, from D1, 1
  have s2 : s > 0 := by linarith only [s1, hD1]
  -- 3. mun:abs-nonneg x := M
  have s3 : abs M ≥ 0 := by
    have hI : 0 ≤ abs M := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (M : ℂ))))
    exact hI
  set t : ℝ := abs M + 1 with hD2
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
    -- 7.7. mun:quotient-real x := ε, y := 2·t, from 7.5
    have r138_1 : 2 * t ≠ 0 := by exact s7_5
    set m : ℝ := min 1 (ε / (2 * t)) with hD3
    -- 7.8. mun:lt-min z := 0, x := 1, y := ε/(2·t), from 7.6
    have r143_1 : t > 0 := by exact s4
    have r143_2 : (0 : ℤ) < 1 := by norm_num
    have s7_8 : 0 < min 1 (ε / (2 * t)) := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := (1 : ℝ)) (y := ε / (2 * t)))).mpr ⟨by norm_num, s7_6⟩
    -- 7.9. inequalities, from D3, 7.8
    have s7_9 : m > 0 := by linarith only [s7_8, hD3]
    -- 7.10. def:tends-to x := a, from H5
    have s7_10 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := a) (L := L))).mp hH5
    -- 7.11. def:tends-to x := b, L := M, from H6
    have s7_11 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - M) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := b) (L := M))).mp hH6
    -- 7.12. instantiate ε := m in line 7.10, from 7.9
    have s7_12 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n - L) < m) := by exact (s7_10 m s7_9)
    -- 7.13. instantiate ε := ε/(2·s) in line 7.11, from 7.3
    have r160_1 : s > 0 := by exact s2
    have s7_13 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (b n - M) < ε / (2 * s)) := by exact (s7_11 (ε / (2 * s)) s7_3)
    -- 7.14. obtain P from line 7.12
    obtain ⟨P, s7_14a, s7_14b⟩ := s7_12
    -- 7.15. obtain Q from line 7.13
    obtain ⟨Q, s7_15a, s7_15b⟩ := s7_13
    -- 7.16. inequalities, from 7.15
    have s7_16 : Q > 0 := by linarith only [s7_15a]
    -- 7.17. inequalities
    have s7_17 : P + Q ≥ P := by linarith only [s7_16]
    -- 7.18. inequalities, from 7.14
    have s7_18 : P > 0 := by linarith only [s7_14a]
    -- 7.19. inequalities
    have s7_19 : P + Q ≥ Q := by linarith only [s7_18]
    -- 7.20. proof
    have s7_20 : ∀ n : ℤ, 0 < n → n ≥ P + Q → abs (a n * b n - L * M) < ε := by
      intro n hK2
      intro hA2
      -- 7.20.1. transitivity, from A2, 7.17
      have s7_20_1 : n ≥ P := by exact le_trans s7_17 hA2
      -- 7.20.2. transitivity, from A2, 7.19
      have s7_20_2 : n ≥ Q := by exact le_trans s7_19 hA2
      -- 7.20.3. instantiate n := n in line 7.14, from 7.20.1
      have s7_20_3 : abs (a n - L) < m := by exact (s7_14b n hK2 s7_20_1)
      -- 7.20.4. instantiate n := n in line 7.15, from 7.20.2
      have r202_1 : s > 0 := by exact s2
      have s7_20_4 : abs (b n - M) < ε / (2 * s) := by exact (s7_15b n hK2 s7_20_2)
      -- 7.20.5. mun:lt-min z := |a(n) − L|, x := 1, y := ε/(2·t), from D3, 7.20.3
      have r206_1 : t > 0 := by exact s4
      have s7_20_5 : abs (a n - L) < 1 ∧ abs (a n - L) < ε / (2 * t) := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (a n - L)) (x := (1 : ℝ)) (y := ε / (2 * t)))).mp s7_20_3).1, by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (a n - L)) (x := (1 : ℝ)) (y := ε / (2 * t)))).mp s7_20_3).2⟩
      -- 7.20.6. algebra
      have s7_20_6 : a n - L + L = a n := by ring1
      -- 7.20.7. calculation
      have s7_20_7 : abs (a n) ≤ abs (a n - L) + abs L := by
        calc abs (a n) = abs (a n - L + L) := congrArg (fun u : ℝ => abs u) s7_20_6.symm
          _ ≤ abs (a n - L) + abs L := by exact (Parley.Proofs.Wiedijk.TriangleInequality.TriangleInequality.triangle_inequality (a := a n - L) (b := L))
      -- 7.20.8. inequalities
      have s7_20_8 : abs (a n - L) + abs L < abs L + 1 := by linarith only [s7_20_5.1]
      -- 7.20.9. transitivity, from 7.20.7, 7.20.8
      have s7_20_9 : abs (a n) < abs L + 1 := by exact lt_of_le_of_lt s7_20_7 s7_20_8
      -- 7.20.10. substitute s = |L| + 1 (D1) into line 7.20.9
      have s7_20_10 : abs (a n) < s := Eq.subst (motive := (fun u : ℝ => abs (a n) < u)) hD1.symm s7_20_9
      -- 7.20.11. calculation
      have r235_3 : 2 * s ≠ 0 := by exact s7_2
      have s7_20_11 : abs (a n * (b n - M)) < ε / 2 := by
        calc abs (a n * (b n - M)) < s * (ε / (2 * s)) := by exact (Parley.Proofs.Hammack.ProductOfSequenceLimits.BoundedTimesSmall.bounded_times_small (C := a n) (u := b n - M) (K := s) (d := ε / (2 * s)) s2 s7_20_10 s7_20_4)
          _ = ε / 2 := by have hz1 : s ≠ 0 := right_ne_zero_of_mul r235_3; field
      -- 7.20.12. calculation
      have r243_2 : 2 * t ≠ 0 := by exact s7_5
      have s7_20_12 : abs (M * (a n - L)) < ε / 2 := by
        calc abs (M * (a n - L)) < t * (ε / (2 * t)) := by exact (Parley.Proofs.Hammack.ProductOfSequenceLimits.BoundedTimesSmall.bounded_times_small (C := M) (u := a n - L) (K := t) (d := ε / (2 * t)) s4 s6 s7_20_5.2)
          _ = ε / 2 := by have hz1 : t ≠ 0 := right_ne_zero_of_mul r243_2; field
      -- 7.20.13. algebra
      have s7_20_13 : a n * b n - L * M = a n * (b n - M) + M * (a n - L) := by ring1
      -- 7.20.14. inequalities, from 7.20.11, 7.20.12
      have s7_20_14 : abs (a n * (b n - M)) + abs (M * (a n - L)) < ε / 2 + ε / 2 := by linarith only [s7_20_11, s7_20_12]
      -- 7.20.15. calculation
      calc abs (a n * b n - L * M) = abs (a n * (b n - M) + M * (a n - L)) := congrArg (fun u : ℝ => abs u) s7_20_13
        _ ≤ abs (a n * (b n - M)) + abs (M * (a n - L)) := by exact (Parley.Proofs.Wiedijk.TriangleInequality.TriangleInequality.triangle_inequality (a := a n * (b n - M)) (b := M * (a n - L)))
        _ < ε / 2 + ε / 2 := s7_20_14
        _ = ε := by ring1
    -- 7.21. exhibit, from 7.20
    exact ⟨P + Q, add_pos (s7_14a) (s7_15a), s7_20⟩
  -- 8. def:tends-to L := L·M, from 7
  exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := (fun n : ℤ => a n * b n)) (L := L * M))).mpr s7

end Parley.Proofs.Hammack.ProductOfSequenceLimits.ProductOfSequenceLimits
