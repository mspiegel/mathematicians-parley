module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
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
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-header-define-the-statement-leaves-out.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AHeaderDefineTheStatementLeavesOut.AHeaderDefineTheStatementLeavesOut

theorem a_header_define_the_statement_leaves_out (n : ℤ) (hH1 : 0 < n) :
    (∀ k : ℤ, k ∈ Finset.Icc 1 n → k ^ (n - 1).toNat % n ∈ Finset.Icc (0 : ℤ) (n - 1)) := by
  set! f : ℤ → ℤ := fun k : ℤ => k ^ (n - 1).toNat % n with hD1
  -- 1. mun:nat-minus-one
  have s1 : 0 ≤ n - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := n) hH1)
  -- 2. proof
  have s2 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ f k := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 2.1. mun:power-integer m := n − 1, from 1
    -- 2.2. mun:mod-natural, from 2.1
    have s2_2 : 0 ≤ k ^ (n - 1).toNat % n := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_natural (a := k ^ (n - 1).toNat) (b := n) hH1)
    -- 2.3. D1, from K1
    have s2_3 : f k = k ^ (n - 1).toNat % n := by simp (disch := omega) only [hD1]
    -- 2.4. substitute f(k) = (k^(n − 1)) mod n (line 2.3) into line 2.2
    exact Eq.subst (motive := (fun t : ℤ => 0 ≤ t)) s2_3.symm s2_2
  -- 3. proof
  intro k hK2
  have hK2_bounds := Finset.mem_Icc.mp hK2
  -- 3.1. mun:power-integer m := n − 1, from 1
  -- 3.2. mun:mod-less, from 3.1
  have s3_2 : k ^ (n - 1).toNat % n < n := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_less (a := k ^ (n - 1).toNat) (b := n) hH1)
  -- 3.3. D1, from K2
  have s3_3 : f k = k ^ (n - 1).toNat % n := by simp (disch := omega) only [hD1]
  -- 3.4. substitute f(k) = (k^(n − 1)) mod n (line 3.3) into line 3.2
  have s3_4 : f k < n := Eq.subst (motive := (fun t : ℤ => t < n)) s3_3.symm s3_2
  -- 3.5. mun:range-from-bounds, from 3.4
  have r53_1 : 0 ≤ f k := by exact (s2 k hK2)
  have s3_5 : f k ∈ Finset.Icc (0 : ℤ) (n - 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_from_bounds (m := n) hH1 (x := f k) r53_1 s3_4)
  -- 3.6. substitute f(k) = (k^(n − 1)) mod n (line 3.3) into line 3.5
  exact Eq.subst (motive := (fun t : ℤ => t ∈ Finset.Icc (0 : ℤ) (n - 1))) s3_3 s3_5

end Parley.Tests.Elaborator.AHeaderDefineTheStatementLeavesOut.AHeaderDefineTheStatementLeavesOut
