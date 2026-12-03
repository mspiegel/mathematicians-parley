module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from tests/stdlib/sums.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sums.Range0

theorem range0 (n : ℤ) (hH1 : 0 ≤ n) (k : ℝ) (hH3 : ∃ m : ℤ, (m : ℝ) = k ∧ m ∈ Finset.Icc (0 : ℤ) n) :
    ((∃ m : ℤ, 0 ≤ m ∧ (m : ℝ) = k) ∧ k ≤ (n : ℝ)) := by
  -- 1. def:sums-range0, from H3
  rw [← (Classical.choose_spec hH3).1]; have := (Classical.choose_spec hH3).2; exact (⟨⟨(Classical.choose hH3), (((Parley.Items.Stdlib.Sums.def_range0 (k := (Classical.choose hH3)) (n := n) hH1)).mp (Classical.choose_spec hH3).2).1, rfl⟩, by exact_mod_cast (((Parley.Items.Stdlib.Sums.def_range0 (k := (Classical.choose hH3)) (n := n) hH1)).mp (Classical.choose_spec hH3).2).2⟩)

end Parley.Tests.Stdlib.Sums.Range0
