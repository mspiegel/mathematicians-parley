module

public import Mathlib.Algebra.Group.Monoid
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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.OffTheDiagonal

lemma off_the_diagonal (p : ℤ) (hH1 : 0 < p) (q : ℤ) (hH2 : 0 < q) (h : ℤ) (hH3 : 0 < h) (hH4 : p = 2 * h + 1) (hH5 : (Int.gcd q p : ℤ) = 1) (x : ℤ) (hH6 : x ∈ Finset.Icc (1 : ℤ) h) (y : ℤ) :
    q * x - p * y ≠ 0 := by
  -- 1. inequalities, from H3
  have s1 : h < 2 * h + 1 := by linarith only [hH3]
  -- 2. substitute p = 2·h + 1 (H4) into line 1
  have s2 : h < p := Eq.subst (motive := (fun t : ℤ => h < t)) hH4.symm s1
  -- 3. calculation
  have s3 : x < p := by
    calc x ≤ h := (Finset.mem_Icc.mp hH6).2
      _ < p := s2
  -- 4. mun:below-not-divisible, from 3
  have s4 : ¬ p ∣ x := by exact (Parley.Items.Stdlib.Divisibility.mun_below_not_divisible (n := p) hH1 (x := x) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH6).1) s3)
  -- 5. contradiction
  intro hS1
  -- 5.1. calculation
  have s5_1 : x * q = p * y := by
    calc x * q = q * x - p * y + p * y := by ring1
      _ = 0 + p * y := congrArg (fun t : ℤ => t + p * y) hS1
      _ = p * y := by
          refine (show 0 + p * y = p * y ↔ p * y = p * y by simp only [zero_add]).mpr ?_
          ring1
  -- 5.2. def:divides d := p, n := x·q, from 5.1
  have s5_2 : p ∣ x * q := ((Parley.Items.Stdlib.Divisibility.def_divides (d := p) (n := x * q))).mpr ⟨y, s5_1⟩
  -- 5.3. thm:coprime-divides, from H5, 5.2
  have s5_3 : p ∣ x := by exact (Parley.Items.Stdlib.Divisibility.thm_coprime_divides (x := x) (c := q) (n := p) hH1 s5_2 hH5)
  exact s4 s5_3

end Parley.Proofs.Wiedijk.QuadraticReciprocity.OffTheDiagonal
