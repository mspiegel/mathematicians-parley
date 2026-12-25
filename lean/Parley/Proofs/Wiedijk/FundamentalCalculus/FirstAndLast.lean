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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.FirstAndLast

lemma first_and_last (n : ℤ) (hH1 : 0 < n) :
    (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n ∧ n ∈ Finset.Icc (0 : ℤ) n := by
  -- 1. inequalities, from H1
  have s1 : 0 ≤ n := by linarith only [hH1]
  -- 2. def:range-between, from 1
  have s2 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := (0 : ℤ)) (a := (0 : ℤ)) (b := n))).mpr ⟨by norm_num, s1⟩
  -- 3. def:range-between, from 1
  have r102_1 : n ≤ n := by linarith
  have s3 : n ∈ Finset.Icc (0 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := n) (a := (0 : ℤ)) (b := n))).mpr ⟨s1, r102_1⟩
  -- 4. join 2, 3
  have s4a : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) n := s2
  have s4b : n ∈ Finset.Icc (0 : ℤ) n := s3
  exact ⟨s4a, s4b⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.FirstAndLast
