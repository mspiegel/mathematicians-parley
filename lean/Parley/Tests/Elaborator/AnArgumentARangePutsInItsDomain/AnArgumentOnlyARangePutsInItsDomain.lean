module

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

namespace Parley.Tests.Elaborator.AnArgumentARangePutsInItsDomain.AnArgumentOnlyARangePutsInItsDomain

theorem an_argument_only_a_range_puts_in_its_domain (N : ℤ) (hH2 : N ∈ Finset.Icc (0 : ℤ) (9 : ℤ)) (b : ℤ → ℤ) (hD1 : b 0 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → b (k + 1) = b k + 1)) :
    b (N + 1) = b N + 1 := by
  -- 1. D1, from H2
  have hyp := hD1.2 N (le_trans (by norm_num) (Finset.mem_Icc.mp hH2).1); ring_nf at hyp ⊢; linarith

end Parley.Tests.Elaborator.AnArgumentARangePutsInItsDomain.AnArgumentOnlyARangePutsInItsDomain
