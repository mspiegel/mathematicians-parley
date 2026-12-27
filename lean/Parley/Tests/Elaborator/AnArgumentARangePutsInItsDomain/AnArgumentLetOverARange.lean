module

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
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/an-argument-a-range-puts-in-its-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnArgumentARangePutsInItsDomain.AnArgumentLetOverARange

theorem an_argument_let_over_a_range (N : ℤ) (hH1 : N ∈ Finset.Icc (1 : ℤ) (9 : ℤ)) (b : ℤ → ℤ) (hD1 : b 0 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → b (k + 1) = @ite _ (k ≥ 1) (Classical.propDecidable (k ≥ 1)) 0 (b k + 1))) :
    b (N + 1) = 0 := by
  -- 1. D1, from H1
  have hyp := hD1.2 N (le_trans (by norm_num) (Finset.mem_Icc.mp hH1).1); rw [ite_eq_left (Finset.mem_Icc.mp hH1).1] at hyp; ring_nf at hyp ⊢; linarith

end Parley.Tests.Elaborator.AnArgumentARangePutsInItsDomain.AnArgumentLetOverARange
