module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.StepEnds

lemma step_ends (n : ℤ) (hH1 : 0 < n) (k : ℤ) (hH2 : k ∈ Finset.Icc (1 : ℤ) n) :
    k ∈ Finset.Icc (0 : ℤ) n ∧ k - 1 ∈ Finset.Icc (0 : ℤ) n := by
  -- 1. mun:range-bounds, from H2
  have s1 : 1 ≤ k ∧ k ≤ n := ⟨by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (1 : ℤ)) (b := n) (k := k) hH2), by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := n) (k := k) hH2)⟩
  -- 2. def:range-between, from 1
  have r79_1 : 0 ≤ k := by linarith only [s1.1]
  have s2 : k ∈ Finset.Icc (0 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := k) (a := (0 : ℤ)) (b := n))).mpr ⟨r79_1, s1.2⟩
  -- 3. def:range-between
  have r83_1 : 0 ≤ k - 1 := by linarith only [s1.1]
  have r83_2 : k - 1 ≤ n := by linarith only [s1.2]
  have s3 : k - 1 ∈ Finset.Icc (0 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := k - 1) (a := (0 : ℤ)) (b := n))).mpr ⟨r83_1, r83_2⟩
  -- 4. join 2, 3
  have s4a : k ∈ Finset.Icc (0 : ℤ) n := s2
  have s4b : k - 1 ∈ Finset.Icc (0 : ℤ) n := s3
  exact ⟨s4a, s4b⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.StepEnds
